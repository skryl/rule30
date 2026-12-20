import Rule30.LampStopBankSource

/-!
The compact detector needs only the finite launch east of its
initial edge. Any other experiment may start at the next site.
Its data will have no effect on the certified detector result.
This gives coexistence, not a causal connection across that cut.
-/
namespace Rule30.LampStop.Bank
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action)
open DoubleRelay.Bobbin Track
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2000000

def cut (n : Nat) := port n n+122
def seam (n : Nat) := cut (2*n)

variable {x y : Row} {j : Int} {i : Fin 4}

theorem bounded (h : ∀r<j,x r=y r) (t : Nat) (s : Int) (l : s+↑t<j) :
    run x t s=run y t s := by
  induction t generalizing s with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih (s-1) (by omega),ih s (by omega),ih (s+1) (by omega)]

theorem starts (w : Row) (h : ∀r<j+122,x r=Wheel.launch w j i r) :
    Wheel.Edge x j .a i ∧ ∀r<j,x r=w r := by
  obtain ⟨d,v⟩ := Wheel.starts w j i
  have c : ∀ i : Fin 4,Wheel.Lane.a.offset i≤42 ∧
      2*Wheel.Lane.a.offset i+(Wheel.Lane.a.state i).width≤122 := by decide +kernel
  have l := c i
  refine ⟨⟨?_,?_,d.2.2⟩,fun r e => (h r (by omega)).trans (v r e)⟩
  · intro t a
    obtain ⟨p,b,z⟩ := d.1 t a
    refine ⟨p,?_,z⟩
    intro k m
    rw [Ruler.frame,bounded h _ _ (by omega)]
    exact b k m
  intro k m
  rw [Ruler.frame,bounded h _ _ (by omega)]
  exact d.2.1 k m

theorem opened (q : Q) (v : List Action) (f : Q → Bool)
    (h : ∀r<cut v.length,x r=board q v f r) :
    Wheel.Edge x (port v.length v.length) .a (pack q) ∧
      ∀r<port v.length v.length,x r=Wheel.west (time v.length) (script v f) r := by
  simp only [cut,board,Wheel.install,Wheel.steps,total] at h
  exact starts _ h

theorem openFires (q : Q) (v : List Action) (f : Q → Bool)
    (h : ∀r<cut v.length,x r=board q v f r) (t : Nat) :
    detector.fires (run x t) ↔ t=date v.length ∧ f (scan q v)=true := by
  obtain ⟨a,d⟩ := opened q v f h
  rw [port,←total v f] at a d
  have k := Wheel.trigger (t:=0) (z:=x) (by rw [total,Nat.add_zero];rfl) a d t
  rw [trigger] at k
  exact k

theorem openReady (q : Q) (u v : List Action) (f : Q → Bool)
    (h : ∀r<cut (u++v).length,x r=board q (u++v) f r) :
    let n := (u++v).length
    let y := run x (stamp u.length)
    let j := port n v.length
    Wheel.Edge y j .a (pack (scan q u)) ∧
      ∀r,r<j → y r=Wheel.west (time n) (script v f) r := by
  obtain ⟨a,d⟩ := opened q (u++v) f h
  have r : script (u++v) f=orders u++script v f := by
    simp only [script,orders,List.flatMap_append,List.append_assoc]
  rw [Wheel.west,total,r,Wheel.tape_append] at d
  have z := Wheel.flow a d
  rw [←port,count,act,←Nat.mul_assoc,show port (u++v).length (u++v).length-935*↑(8*u.length:Nat)=
    port (u++v).length v.length by unfold port Wheel.origin width;rw [List.length_append];omega] at z
  simp only [Wheel.west,total]
  exact z

theorem openRead (q : Q) (u v : List Action) (f : Q → Bool)
    (h : ∀r<cut (u++v).length,x r=board q (u++v) f r) :
    pair x (u++v).length u.length v.length=scan q u := by
  obtain ⟨a,d⟩ := openReady q u v f h
  obtain ⟨op,r,k,_⟩ := nonempty v f
  rw [Wheel.west,total,k,Wheel.tape] at d
  obtain ⟨g,b⟩ := (Wheel.Raw.active a d).shows
  rw [pair,run_add,g,b,low,high]

variable {α : Type} (c : Controller α) (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
  (a : Alphabet α) {w : List α}
include ne a

theorem openDetector (e : Ready c w) (f : Continues c w)
    (h : ∀i<seam w.length,x i=code c w i) (t : Nat) :
    detector.fires (run x t) ↔ t=date (2*w.length) ∧ Halt2 c w := by
  have q := openFires (x:=x) zero (both c w) (testHead c w) (by rw [short];exact h) t
  rw [short,verdict c ne a (Track.initial (w:=w) e.1) e f] at q
  exact q

end Rule30.LampStop.Bank
