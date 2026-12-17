import Rule30.BobbinStationReceiver
import Rule30.BobbinStationCells

/-!
The same two reads recur at each new address on a single orbit.
The whole cone of the stationary decision depends on just two
variable literal sites. A different western preparation behind
that cone cannot affect the decision or any earlier observation.
-/
namespace Rule30.Quad.Command.BobbinStation.Home
open Flight (span site Blank)
open Fresh (assign)
set_option Elab.async false
set_option maxHeartbeats 1500000

def Local (x y : Row) (a z : Int) := ∀ i, a≤i → x (i+z)=y i
variable {x y : Row} {a z : Int}

theorem Local.next (h : Local x y a z) (t : Nat) :
    Local (run x t) (run y t) (a+↑t) z := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro i hi
    rw [run,run,Rule30.step,Rule30.step,
      show i+z-1=i-1+z by omega,show i+z+1=i+1+z by omega,
      ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]

theorem Local.write (h : Local x y a z) (j : Int) (v : Bool) :
    Local (assign x (j+z) v) (assign y j v) a z := by
  intro i hi
  simp only [assign,show (i+z=j+z)=(i=j) by apply propext;omega,h _ hi]

theorem sameAlarm (h : ∀ i, -33≤i → i≤6 → x i=y i) :
    Pair.detector.fires x ↔ Pair.detector.fires y := by
  rw [Pair.detector,triggered,triggered]
  constructor
  · intro f i hi
    rw [←h _ (by omega) (by omega)]
    exact f _ hi
  intro f i hi
  rw [h _ (by omega) (by omega)]
  exact f _ hi

variable (m n : Nat) (p q : Bool)

theorem cone (h : ∀ i : Int, -6289-↑(span m n)≤i → x i=startRow m n p q i)
    (t : Nat) (le : t≤span m n+6256) :
    Pair.detector.fires (run x t) ↔ t=span m n+6256 ∧ (p && q)=true := by
  have s : Local x (startRow m n p q) (-6289-↑(span m n)) 0 := by
    intro i hi
    rw [Int.add_zero,h _ hi]
  rw [←approaching m n p q t]
  apply sameAlarm
  intro i lo _
  simpa only [Int.add_zero] using s.next t i (by omega)

def copy (m n k : Nat) (p q : Bool) (t : Nat) : Row := fun i =>
  run (startRow m n p q) (span m k+t) (site m n k i)

theorem replay (bound : 6352≤m) (k t : Nat) (i : Int) (lo : -6289+↑t≤i) :
    copy m n k p q t i=run (row p q) t i :=
  Flight.replay (blank p q) _ _ _ _ _ (by omega)

theorem absolute (t : Nat) :
    copy m n n p q t=run (startRow m n p q) (span m n+t) := by
  funext i
  rw [copy,site,show i-↑(span m n)+↑(span m n)=i by omega]

theorem recurring (bound : 6352≤m) (k : Nat) :
    let f := copy m n k p q
    f 8 1=p ∧ f 552 1=q ∧ f 1088 1081=p ∧ f 1088 537=q ∧ f 1088 6=false ∧
    f 5992 1=Pair.nand p q ∧ f 6256 6=(p && q) ∧
    (Pair.detector.fires (f 6256) ↔ (p && q)=true) := by
  obtain ⟨a,b,c,d,e,g,j⟩ := writes p q
  refine ⟨(replay m n p q bound k _ _ (by decide)).trans a,
    (replay m n p q bound k _ _ (by decide)).trans b,
    (replay m n p q bound k _ _ (by decide)).trans c,
    (replay m n p q bound k _ _ (by decide)).trans d,
    (replay m n p q bound k _ _ (by decide)).trans e,
    (replay m n p q bound k _ _ (by decide)).trans g,
    (replay m n p q bound k _ _ (by decide)).trans j,?_⟩
  have h := sameAlarm (x:=copy m n k p q 6256) (y:=run (row p q) 6256)
    (fun i lo _ => replay _ _ _ _ bound _ _ _ (by omega))
  rw [h,ordinary]
  simp

theorem fresh (k : Nat) :
    startRow m n p q (site m n k 1081)=false ∧
    startRow m n p q (site m n k 537)=false := by
  have b := (backgrounds m n p q).2
  exact ⟨b _ (by unfold site;omega),b _ (by unfold site;omega)⟩

theorem stride (k r : Nat) (i : Int) :
    site m n (k+r) i=site m n k i+↑(span m r) := by
  have a : span m (k+r)=span m k+span m r := Nat.add_mul _ _ _
  rw [site,site,a]
  omega

end Rule30.Quad.Command.BobbinStation.Home
