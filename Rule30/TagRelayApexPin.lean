import Rule30.TagRelayApexPinLand
import Rule30.TagRelayApexBridgeCompile

/-! One live sample together with an eight-state register selects any
one of sixteen independently programmed outputs. The ordinary orbit
uses the bit supplied by the phase. Replacing only that site leaves
the western program and the entire next continuation unchanged. -/
namespace Rule30.TagRelay.Apex.Pin
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)

abbrev Table := Mark → Bool → Nibble

def choose (f : Table) (i : Nibble) := f (decode i).1 (decode i).2
def script (f : Table) := Sixteen.Switch.compile (fun i => Bridge.output (choose f i))
def west (f : Table) (y : Row) := supply (Sixteen.Switch.issue (script f) (Lift.supply y))
def drive (f : Table) (y : Row) := route Cross.reader 43662 (west f y)

def replace (x : Row) (b : Bool) : Row := fun j => if j=42512 then b else x j
def write (x : Row) (b : Bool) := replace (run x 440031) b

variable {x y : Row} {i : Nibble} {m : Mark} {j : Int} {f : Table}

theorem single (x : Row) (j : Int) :
    write x false j≠write x true j ↔ j=42512 := by
  by_cases z : j=42512 <;> simp [write,replace,z]

theorem message_at (g : Ready x (drive f y) i) :
    LeftEq (view (run x 440031) 42512) (west f y) ∧
    Has (view (run x 440031) 42512) 0 38 (Cross.message i) :=
  received (r:=Cross.reader) (n:=43662) (y:=west f y) g (by decide)
    Cross.aligned Cross.quiet (Cross.recognized i)

theorem generated (g : Ready x (drive f y) i) :
    run x 440031 42512=sense i :=
  ((message_at g).2 0 (by decide)).symm

theorem sample (g : Ready x (drive f y) (encode m)) :
    run x 440031 42512=head m := (generated g).trans (sensed _)

theorem written (g : Ready x (drive f y) i) (b : Bool) :
    LeftEq (view (write x b) 42512) (west f y) ∧
    Has (view (write x b) 42512) 0 38 (word i b) := by
  obtain ⟨h,r⟩ := message_at g
  constructor
  · intro k l
    rw [view,write,replace,if_neg (by omega)]
    exact h k l
  intro k l
  rw [known _ _ _ l,view,write,replace]
  split
  · rename_i u
    subst k
    simp
  rw [if_neg (by omega)]
  exact r _ l

theorem selected (g : Ready x (drive f y) i) (b : Bool) :
    Ready (run (write x b) 101928) y (choose f (arrive i b)) := by
  have a := written g b
  have l := landed (i:=i) (b:=b) (y:=Sixteen.Switch.issue (script f) (Lift.supply y)) a.1 a.2
  have t := Sixteen.Switch.action (fun j => Bridge.output (choose f j)) (y:=Lift.supply y) l
  have u := Lift.landed t
  have e : view (run (view (run (view (run (view (write x b) 42512) 221) (-102))
      101264) (-42240)) 443) (-170)=run (write x b) 101928 := by
    funext k
    rw [Fir.view_run,Fir.view_run,←run_add,Fir.view_run,←run_add,Fir.view_run]
    simp only [view]
    congr 1 <;> omega
  rwa [e,Bridge.after] at u

theorem result (g : Ready x (drive f y) (encode m)) (b : Bool) :
    Ready (run (write x b) 101928) y (f m b) := by
  have h := selected g b
  rwa [choose,pair] at h

theorem unchanged (g : Ready x (drive f y) i) : write x (sense i)=run x 440031 := by
  funext k
  rw [write,replace]
  split
  · rename_i e
    subst k
    exact (generated g).symm
  rfl

theorem send (g : Ready x (drive f y) i) :
    Ready (run x 541959) y (choose f (arrive i (sense i))) := by
  have h := selected g (sense i)
  rwa [unchanged g,←run_add] at h

theorem ordinary (g : Ready x (drive f y) (encode m)) :
    Ready (run x 541959) y (f m (head m)) := by
  have h := send g
  rwa [choose,sensed,pair] at h

theorem same (f : Table) (l : j<0)
    (h : ∀r : Int,j+541959≤r → r<0 → x r=y r) :
    drive f x j=drive f y j := by
  apply route_same Cross.reader 43662 l
  intro u a b
  apply Direct.agrees (n:=(-u-323).toNat) _ _ _ _ _ _ (by omega) b
  intro v c d
  apply Sixteen.Switch.issue_same (script f) d
  intro w e g
  apply Lift.supply_agrees (n:=(-w-613).toNat) _ _ (by omega) g
  intro k p q
  have z : Cross.reader.width=1518 := rfl
  have sizes := Sixteen.Switch.geometry (fun i => Bridge.output (choose f i))
  rw [script,sizes.1,sizes.2] at e
  exact h k (by omega) q

def command (f : Table) : Command where
  cost := 541959
  positive := by decide
  state i := choose f (arrive i (sense i))
  tape := drive f
  send := send
  same := same f

theorem state (f : Table) (m : Mark) : (command f).state (encode m)=f m (head m) := by
  change choose f (arrive (encode m) (sense (encode m)))=_
  rw [choose,sensed,pair]

end Rule30.TagRelay.Apex.Pin
