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



 
