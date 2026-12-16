import Rule30.TagRelayApexPinTwinLand
import Rule30.TagRelayApexBridgeCompile

/-! A stationary two-bit register with two separately replaceable
operand cells. All sixteen combinations of the old register and the
new pair share both the physical program and the continuation. -/
namespace Rule30.TagRelay.Apex.Pin.Twin
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fir (view)
open Rule30.Packet (Has)
open Routing.Op (LeftEq)

abbrev Table := Pair → Pair → Nibble

def choose (f : Table) (i : Nibble) := f (decode i).1 (decode i).2
def script (f : Table) := Sixteen.Switch.compile (fun i => Bridge.output (choose f i))
def west (f : Table) (y : Row) := supply (Sixteen.Switch.issue (script f) (Lift.supply y))
def drive (f : Table) (y : Row) := route Cross.reader 43674 (lead (west f y))

def read (x : Row) : Pair := (run x 440164 42518,run x 440164 42523)
def replace (x : Row) (b : Pair) : Row := fun j =>
  if j=42518 then b.1 else if j=42523 then b.2 else x j
def write (x : Row) (b : Pair) := replace (run x 440164) b

variable {x y : Row} {i : Nibble} {m : Pair} {j : Int} {f : Table}

theorem independent (x : Row) (a b : Pair) (j : Int) :
    write x a j≠write x b j ↔ (j=42518 ∧ a.1≠b.1) ∨ (j=42523 ∧ a.2≠b.2) := by
  by_cases q : j=42518
  · subst j
    simp [write,replace]
  by_cases r : j=42523 <;> simp [write,replace,q,r]

theorem message_at (g : Ready x (drive f y) i) :
    LeftEq (view (run x 440164) 42518) (west f y) ∧
    Has (view (run x 440164) 42518) 0 31 (ink i) := by
  have r : LeftEq (view (run x 440151) 42524) (lead (west f y)) ∧
      Has (view (run x 440151) 42524) 0 38 (Cross.message i) :=
    received (r:=Cross.reader) (n:=43674) (y:=lead (west f y)) g (by decide)
      Cross.aligned Cross.quiet (Cross.recognized i)
  have m := prepared r.1 r.2
  have a : view (run (view (run x 440151) 42524) 13) (-6)=view (run x 440164) 42518 := by
    funext k
    rw [Fir.view_run,←run_add]
    simp only [view]
    congr 1 <;> omega
  rwa [a] at m

theorem generated (g : Ready x (drive f y) i) : read x=sense i :=
  by
    have a := (message_at g).2 0 (by decide)
    have b := (message_at g).2 5 (by decide)
    rw [view,show (42518:Int)+(0+↑(0:Nat))=42518 by decide] at a
    rw [view,show (42518:Int)+(0+↑(5:Nat))=42523 by decide] at b
    rw [read,sense,a,b]

theorem sample (g : Ready x (drive f y) (encode m)) :
    read x=m := (generated g).trans (sensed _)

theorem written (g : Ready x (drive f y) i) (b : Pair) :
    LeftEq (view (write x b) 42518) (west f y) ∧
    Has (view (write x b) 42518) 0 31 (word i b) := by
  obtain ⟨h,r⟩ := message_at g
  constructor
  · intro k l
    rw [view,write,replace,if_neg (by omega),if_neg (by omega)]
    exact h k l
  intro k l
  rw [known _ _ _ l,view,write,replace]
  by_cases a : k=0
  · rw [if_pos a,if_pos (by omega)]
  rw [if_neg a,if_neg (show (42518:Int)+(0+↑k)≠42518 by omega)]
  by_cases w : k=5
  · rw [if_pos w,if_pos (by omega)]
  rw [if_neg w,if_neg (by omega)]
  exact r _ l

theorem selected (g : Ready x (drive f y) i) (b : Pair) :
    Ready (run (write x b) 101941) y (choose f (arrive i b)) := by
  have a := written g b
  have l := landed (i:=i) (u:=b) (y:=Sixteen.Switch.issue (script f) (Lift.supply y)) a.1 a.2
  have t := Sixteen.Switch.action (fun j => Bridge.output (choose f j)) (y:=Lift.supply y) l
  have u := Lift.landed t
  have e : view (run (view (run (view (run (view (write x b) 42518) 234) (-108))
      101264) (-42240)) 443) (-170)=run (write x b) 101941 := by
    funext k
    rw [Fir.view_run,Fir.view_run,←run_add,Fir.view_run,←run_add,Fir.view_run]
    simp only [view]
    congr 1 <;> omega
  rwa [e,Bridge.after] at u

theorem result (g : Ready x (drive f y) (encode m)) (b : Pair) :
    Ready (run (write x b) 101941) y (f m b) := by
  have h := selected g b
  rwa [choose,pair] at h

theorem untouched (x : Row) : write x (read x)=run x 440164 := by
  funext k
  rw [write,replace,read]
  by_cases h : k=42518
  · subst k
    rw [if_pos rfl]
  rw [if_neg h]
  split
  · rename_i e
    rw [e]
  rfl

theorem send (g : Ready x (drive f y) i) :
    Ready (run x 542105) y (choose f (arrive i (sense i))) := by
  have h := selected g (sense i)
  rw [←generated g,untouched,←run_add,generated g] at h
  exact h

theorem ordinary (g : Ready x (drive f y) (encode m)) :
    Ready (run x 542105) y (f m m) := by
  have h := send g
  rwa [choose,sensed,pair] at h

theorem same (f : Table) (l : j<0)
    (h : ∀r : Int,j+542105≤r → r<0 → x r=y r) :
    drive f x j=drive f y j := by
  apply route_same Cross.reader 43674 l
  intro o a b
  apply Direct.agrees (n:=(-o-19).toNat) _ _ _ _ _ _ (by omega) b
  intro u c d
  apply Direct.agrees (n:=(-u-342).toNat) _ _ _ _ _ _ (by omega) d
  intro v p q
  apply Sixteen.Switch.issue_same (script f) q
  intro w e g
  apply Lift.supply_agrees (n:=(-w-613).toNat) _ _ (by omega) g
  intro k r s
  have z : Cross.reader.width=1518 := rfl
  have sizes := Sixteen.Switch.geometry (fun i => Bridge.output (choose f i))
  rw [script,sizes.1,sizes.2] at e
  exact h k (by omega) s

def command (f : Table) : Command where
  cost := 542105
  positive := by decide
  state i := choose f (arrive i (sense i))
  tape := drive f
  send := send
  same := same f

theorem state (f : Table) (m : Pair) : (command f).state (encode m)=f m m := by
  change choose f (arrive (encode m) (sense (encode m)))=_
  rw [choose,sensed,pair]

end Rule30.TagRelay.Apex.Pin.Twin
