import Std
/-! Check finite strip constraints for fourteen consecutive literal
Reed misses. A region lists possible prefixes at a particular tick.
Unknown prefixes are permitted east of the strip. Modulo collisions
and forgotten rows can only admit extra candidates. -/
namespace Rule30.Copper.GuardAperture
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1000000

abbrev Region := Option (List Nat)
abbrev Chart := List Region

def light (t : Nat) :=
  (0x85ade5a420fa313a3bdf23c1cdcca43cbe7:Nat).testBit ((118+39*t)%143)

def send (n t u : Nat) :=
  ((light t).toNat+2*u ^^^ (u ||| u/2)) % 2^(n+1)

def key (x : Nat) := 1 <<< (x%8191)

def mask (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => f x ||| mask f xs

def swept (n t x : Nat) :=
  key (send n t x) ||| key (send n t (x+2^(n+1)))

def select (f : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x::xs => bif f x then x::select f xs else select f xs

def duplicate (h : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => x::(x+h)::duplicate h xs

def more (n t : Nat) : Region → Region
  | none => none
  | some l => some (bif (n<8 && t%11=0) then [8%2^(n+1)] else duplicate (2^n) l)

def left (n t : Nat) : Region → Region → Region
  | some l,some r => some (select (fun y => (mask (swept n t) l).testBit (y%8191)) r)
  | _,r => r

def right (n t : Nat) : Region → Region → Region
  | some l,some r => some (select (fun x => (swept n t x &&& mask key r) != 0) l)
  | l,_ => l

def grow (n : Nat) : Nat → Region → Chart → Chart
  | _,l,[] => [l]
  | t,l,r::rs => l::grow n (t+1) (left n t l (more n (t+1) r)) rs

def back (n : Nat) : Nat → Chart → Chart
  | _,[] => []
  | t,l::ls =>
    match back n (t+1) ls with
    | [] => [l]
    | r::rs => right n t l r::r::rs

def trim : Region → Region
  | none => none
  | some l => if l.length≤56 then some l else none

def layer (n : Nat) : Chart → Chart
  | [] => []
  | l::ls => (back n 0 (grow n 0 (more n 0 l) ls)).map trim

def strip : Nat → Chart
  | 0 => List.replicate 144 (some [0])
  | n+1 => layer n (strip n)

def empty (c : Chart) := c.any (fun z => z==some [])

theorem join (n : Nat) (c d : Chart) (h : strip n=c) (k : layer n c=d) :
    strip (n+1)=d := by rw [strip,h,k]

theorem done (n : Nat) (c : Chart) (h : strip n=c) (k : empty c=true) :
    empty (strip n)=true := by rw [h,k]

end Rule30.Copper.GuardAperture
