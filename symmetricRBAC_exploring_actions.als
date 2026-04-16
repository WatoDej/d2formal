module RBAC

/** A model for symmetric RBAC

	The use of the private keyword means that the 
	elements with this designation
	 cannot be called on in specifications that 
	import this specification into it. 
*/

open util/relation
private open util/ordering[Session] as session_orderings

private abstract sig HierarchyType{}
private abstract sig StaticFeatures extends HierarchyType {}
one sig Sharing extends StaticFeatures{}
private abstract sig DynamicFeatures extends HierarchyType {}
one sig Activation extends DynamicFeatures{}

abstract sig Permission{}

abstract sig Role{
	permissionAssignment: set Permission,
	roleHierarchy: set Role,
	ssod: set Role, /* static seperation of duty */
	dsod: set Role /* dynamic seperation of duty */
}

abstract sig User{
	userAssignment: set Role
}

sig Session {
	var sessions: User -> Role /* captures a user's role activations */
}
	
one sig RBAC {
	type: set HierarchyType,
	var currentSession: Session /* self explanatory */
 }

/** this fact, because it has no temporal operators, 
	is true in the first state, i.e;, state 0, of the trace.
*/
fact initial_evaluation_of_variables{ 
	initialise 	
	inv_static
	inv_dynamic 
}

private pred initialise [] {
	simplifications
	noOrphans

	all f: field$ | gt[#f.value,0] 	/* all the fields are non-empty */

	/* To ensure that we can check dsod activation: for each role that has a dsod
		with another role, ensure that at least one user has both roles */
	all r, q: Role | some r->q & dsod implies   
		some u : User |  r+q in (u.userAssignment + (r+q).^roleHierarchy) 

	/* To ensure that we can exercise a dsod role: for each role,  r,that has a 
		dsod with another role, ensure that at least two users have the role, r */
	all r: Role | some r.dsod implies   
		(some disj u, v : User |  r in (u.userAssignment + 
			u.userAssignment.^roleHierarchy) and
		r in (v.userAssignment + v.userAssignment.^roleHierarchy))

	/* make the first session in the ordering of the sessions the first session */
	univ.currentSession = session_orderings/first

	/* do not put any activations in these sessions */
	all s: Session - session_orderings/first | no s.sessions

	/* show some activations for the first session */
	some session_orderings/first.sessions
}
 
/** These are not invariants per se, just simplifications to make the instances 
	less complex */
private pred simplifications {
	/* a role hierarchy is allowed to be reflexive, 
		but it adds nothing really,  so remove it from the instances generated */
	no iden & roleHierarchy

	/*  no two roles have the same permissions */
	no disj r, q: Role | r.permissionAssignment = q.permissionAssignment

	/* a permission that is inherited should not be explicitly assigned to a 
		role */
	all disj r, q: Role | r->q in roleHierarchy implies 
		no r.permissionAssignment & q.permissionAssignment

	/* if a role inherits another role, both should not be assigned to any one 
		user (as the child role will be  inherited implicitly) */
	all disj r, q: Role, user: User | 
		some r->q &  ^roleHierarchy implies r+q not in user.userAssignment 

	/*  no two roles have the same subset of permissions */
	no disj r, q: Role | r.permissionAssignment in q.permissionAssignment
}

private pred noOrphans {
	/* each user is assigned at least one role */
	dom[userAssignment] = User

	/* each role is assigned to at least one user */
	ran[userAssignment] =  Role

	/* each permission is assigned to at least one role */
	ran[permissionAssignment] = Permission

	/* each role has at least one permission */
	dom[permissionAssignment] = Role 
}

pred inv_static {
	/* Transitivity in the role hierarchy 
	 	The transitive closure can be computed when required, but keep it for now.
	*/
	transitive[roleHierarchy] 

	/* No role contains itself transitively, also makes the role hierarchy  
			anti-symmetric.
		The use of
			roleHierarchy - iden
		is required  prior to computing the transitive closure because the 
		roleHierarchy is allowed to be reflexive 
	*/
	no ^(roleHierarchy - iden) & iden 

	/* Inverted tree for sharing - sharing means a role can have >1 parents in 
		the role hierarchy */
	no type :> Sharing implies all r: Role | lone roleHierarchy.r

	/* If role hierarchy is an Activation Hierarchy, role activation will not 
		automatically activate all the permissions (roles) that are inherited. 

		An interpretation here is to force the parent role to have at least one
		permission that can be activated when that role is activated.

		If the transitive invariant is retained in the specification, we don't 
			need to use ^roleHierarchy. if it is not, change 
			r.roleHierarchy to r.^roleHierarchy
	*/
	some type :> Activation implies 
		all r: Role | some r.roleHierarchy implies some r.permissionAssignment

	/* In a session, a user can only have activated roles to which they are 
		assigned */
	all user: User, session: Session, role: Role |
		session->user->role in sessions implies
			(user->role in userAssignment or  
				user->role in userAssignment.^roleHierarchy)

	/* no role can have reflexive sod constraints */
	no iden & (ssod + dsod) 

	/* a->b in ssod implies b->a in ssod */
	symmetric[ssod] 

	 /* a->b in dsod implies b->a in dsod */
	symmetric[dsod] 

	/* no two roles can have ssod and dsod at the same time */
	no ssod & dsod 

	/* roles in a ssod cannot have a ancestor/descendant relationship
		in the role hierarchy */
	no ssod & ^roleHierarchy

	/* if there is a ssod between roles, a user cannot be assigned both of both */
		no r, q: Role | r->q in ssod  and some u: User | r+q in getRoles[u]

	/* if there is dynamic seperation of duty between two roles, there should be no 
		overlapping permissions between them */
	no r, q: Role | r->q in dsod  and 
		some r.permissionAssignment & q.permissionAssignment
}

pred inv_dynamic{
	/* in any current session, no single user has activated roles that have 
		dsod constraints */
	all user: User | 
		let 
			allAssignedRoles =  getRoles[user] |
		all r, q: Role | 
			(some r->q & dsod  and r+q in allAssignedRoles) implies
				r+q not in univ.currentSession.sessions[user] 
}

pred User.canActivate[role:Role] {
	this->role not in univ.currentSession.sessions
	role in getRoles[this]
	let 
		currentActivations = univ.currentSession.sessions[this],
		potentialActivations = currentActivations + role |
	no potentialActivations->potentialActivations & dsod
}

pred User.canExecute[perm: Permission] {
	perm in 
		currentSession.sessions.permissionAssignment[RBAC][this] 
}

pred hasNextSession {
	some currentSession.session_orderings/next}

fun getNextSession[]: Session { 
	univ.currentSession.session_orderings/next}

fun Session.getNextSession[]: Session { 
	(this.session_orderings/next)}

fun Session.getPreviousSession[]: Session { 
	(this.session_orderings/prev)}

fun getFirstSession[]: Session { session_orderings/first}

fun getLastSession[]: Session { session_orderings/last}

fun User.getRoles[]: Role {
	let 
		direct= this.userAssignment, 
		indirect = direct.^roleHierarchy | 
	direct +indirect
}

fun Permission.getRoles[]: Role {
	let 
		direct = permissionAssignment.this, 
		indirect = this.(~permissionAssignment).^roleHierarchy | 
	direct +indirect
}

fun Role.getUser[]: User {
	let 
		direct= userAssignment.this, 
		indirect = userAssignment.^roleHierarchy.this | 
	direct +indirect
}

fun Role.getPermissions[]: Permission {
	let 
		direct = this.permissionAssignment,
		indirect = this.^roleHierarchy.permissionAssignment |
	direct +indirect
}

fun Permission.getUser[]: User { 
	{u: User | all r: this.getRoles | u in r.getUser[] }
}

run sanity{
	/* show a transitive role */
	some r, q, s : Role | (r->q + q->s) in roleHierarchy
} for 7 expect 1
