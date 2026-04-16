enum Tier{None, Standard, Premium, Restricted } //used for the customer and car
enum Availability{InUse, Unused}

open symmetricRBAC_exploring_actions as rbac /*calling in the symrbac as in the example*/

sig Customer{
	cusLoc: one Address,//customer's address
	membership: one Tier, //every customer has a tier
	currcar: lone Vehicle//the car that a customer is renting, can either have one or no car
	
}

sig Salesperson{//a salesperson is a staff that lets a 
	staffloc: one Store, //the location of the staff member
	client: set Customer,
	rental: client -> Vehicle
}
sig Admin in Salesperson{ //an admin is a staff member with the power to change the status of a customer
	
}

sig Vehicle{
	vtier: one Tier, //every car has a tier that allows customers to rent it. All tiers except resticted
	status: one Availability,
	renter: lone Customer
}{
	
}

sig Store{
	stoLoc: one Address, //the store's address
	cars: set Vehicle//the cars that are associated with the store
}

sig Address{//should allow address adjacency to determine proximity
	closest: set Address,//list of addresses of both customers and other stores
	maxdistance: set Address//the addresses that are the farthest the rentals should be taken from
}


/*RBAC Modelling

/* Extend the abstract signatures from the symmetricRBAC 
	specs with concrete names for your domain 
	Use meaningful names
*//* For reference
one sig Role1, Role2, Role3, Role4, Role5 extends Role {}
one sig Jane, Peter,  John, Phillipa, Benoit extends User {}
one sig P1, P2, P3, P4, P5, P6, P7 extends Permission {}

abstract sig OpTag{}
one sig Initialise, Advance, Activate, Deactivate, Stutter, 
	Op1, Op2, Op3, Op4, Op5, Op6, Op7 extends OpTag{}*/

/*Roles*/
one sig AdminRole, SalespersonRole extends Role{}


/*Permissions*/
one sig Ban/*bans customers*/, Lease/*rents something to a customer*/, Change/*modifies customer tier*/, Cancel /*cancels membership*/, MoveVehicle/*relocates vehicle*/, Return /*log customer return into system*/, Delegate/*Allow additional roles to other roles*/  extends Permission{}

/*Operations*/
abstract sig OpTag{} /**/
one sig Stutter, RentVehicle, ReturnVehicle, RelocateVehicle, ChangeMembership, CancelMembership, BanCustomer extends OpTag{}

one sig System {
	var witness: seq OpTag /*Taking from the example given*/
}

/*Functions, mapped to each Permission to ensure that Roles need Permissions to do work*/

fun rentvehicle[]

//Facts

fact banned_cant_rent{
	let c : Cust
	}



