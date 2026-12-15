import Rule30.CompassGrowthCounterSealRead

/-!
Recover the current instruction from the preserved suffix at a
post-write tick. Rewind only to read the old marker. The observed
bit itself supplies the branch and selects the new delay.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Clock (Crop)
open Ruler (frame)

structure Trial where
  before : Job
  after : Job
  site : Int
  result : Bool
  rest : Nat

variable {k : Nat} (p : Program k) (c : State k)

def choice (w : Nat) (r : Int) (b : Bool) : Trial :=
  let d := update p c b
  ⟨⟨k,p,c⟩,⟨k,p,d⟩,r,b,Fast.date (program p) (w+2) (save p d)-(w+2)/2⟩

def query (w : Nat) (z : Row) :=
  let a := header (limit k) w
  let r := locatePort (program p) w
  let q := registers (program p) (a.pc (limit k)) a.total (gap (reverse z r) a/2)
  choice p (load k q) w r (z r)

def parse (w : Nat) (z : Row) :=
  consult (header 0 w).label fun _ p => query p w z

def scan (s : Crop) := parse (span (Clock.right s)-2) (trace s)

variable {p c} {x z : Row} {u : Window} {r a : Int}

/-- At and above a, ignoring the new gate bit recovers the prior row. -/
theorem rewind (g : ∀ i>0,x i=false) (d : x r=false)
    (h : ∀ i≥a, i≠r → z i=frame x 1 i) :
    ∀ i≥a, reverse z r i=x i := by
  have e (n : Nat) (l : a≤1-↑n) : pair z r n=(x (1-↑n),x (2-↑n)) := by
    induction n with
    | zero => rw [pair,g _ (by omega),g _ (by omega)]
    | succ n ih =>
      rw [pair,ih (by omega),show 1-↑(n+1:Nat)= -(n:Int) by omega,
        show (2:Int)-↑(n+1:Nat)=1-↑n by omega]
      dsimp only
      congr 1
      split
      · rename_i b;rw [b,d]
      rename_i b
      rw [h _ (by omega) b,show 1=(0:Nat)+1 from rfl,Pulse.update,Ruler.origin,
        show -(n:Int)+1=1-↑n by omega,show -(n:Int)+2=2-↑n by omega]
      exact (show ∀ b c : Bool, (b ^^ c ^^ c)=b by decide) _ _
  intro i hi
  rw [reverse]
  split
  · rw [e _ (by omega),show 1-↑((-i).toNat+1:Nat)=i by omega]
  exact (g _ (by omega)).symm

theorem lookup (h : Live p c u) {α : Type} (f : ∀ k, Program k → α) :
    consult (header 0 u.width).label f=f k p := by
  have e := h.access f
  have a := Holds.recovered h (signal (program p) u)
  rw [unchanged] at a
  rwa [dispatch,a.1,Nat.add_sub_cancel] at e

theorem reading (h : Live p c u)
    (a : ∀ i≥(u.field (limit k)).ray, i≠output (program p) u → z i=frame u.data 1 i) :
    let r := output (program p) u
    parse u.width z=choice p c u.width r (z r) := by
  let r := output (program p) u
  let y := u.field (limit k)
  have g : ∀ i>0,u.data i=false := by
    obtain ⟨_,b⟩ := h
    exact b.ready.high
  have e : ∀ i≥y.ray, reverse z r i=u.data i := rewind g (Holds.blank h) a
  have f : gap (reverse z r) y=gap u.data y := by
    unfold gap
    apply congrArg (fun s => Odometer.first s y.distance)
    funext i
    exact e _ (by omega)
  have l : load k (registers (program p) (y.pc (limit k)) y.total
      (gap (reverse z r) y/2))=c := by
    rw [f]
    change load k (read (program p) u)=c
    rw [Holds.readout h,restored]
  rw [parse,lookup h,query]
  exact congrArg (fun q => choice p q u.width r (z r)) l

theorem selected (h : Fast.Delay.Regular (program p) (save p c) u)
    (a : ∀ i≥(u.field (limit k)).ray, z i=frame u.data 1 i) :
    let v := parse u.width z
    v.before=⟨k,p,c⟩ ∧ v.after=⟨k,p,Two.step p c⟩ ∧ v.site=output (program p) u ∧
      v.result=expected p c ∧ 1+v.rest=cost u := by
  let r := output (program p) u
  have l : (u.field (limit k)).ray≤r := by
    obtain ⟨i,g⟩ := h.holds
    have f := g.marker.order
    unfold r
    rw [g.port]
    split <;> omega
  have o : z r=expected p c := by
    rw [a _ l]
    exact (Holds.written h.holds).trans (same_expected p c)
  have v : Live p c u := h.holds
  obtain ⟨_,s,q,w⟩ := h.posted
  dsimp only
  rw [reading v (fun i hi _ => a i hi)]
  change (choice p c u.width r (z r)).before=_ ∧ _
  simp only [show z (output (program p) u)=_ from o,o,choice,actual,←same_step]
  rw [v.times.1,Fast.cost,Fast.jump,if_pos q,w,s]
  exact ⟨trivial,trivial,trivial,trivial,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
