import Rule30.CompassBellCrestTempoFieldCarryClaveTrial

/-! The two post-read changes compose by XOR. This holds for any number of removed earlier candidates on one physical input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
open Pulse (Word)
open Rule30.HiddenTile


variable {w : Word} {t k j i : Nat} {d : Edits}

theorem sensed (x : Row) (a b : Bool) :
    Rule30.step (alter (alter x 1 a) 0 b) 2=(Rule30.step x 2 ^^ a) := by
  simp only [Rule30.step,localRule,show (2:Int)-1=1 by decide,show (2:Int)+1=3 by decide,
    alter,if_neg (by decide : (1:Int)≠0),if_pos rfl,if_neg (by decide : (2:Int)≠0),
    if_neg (by decide : (2:Int)≠1),if_neg (by decide : (3:Int)≠0),
    if_neg (by decide : (3:Int)≠1)]
  exact Bool.xor_right_comm _ _ _

theorem short (w : Word) (d : Edits) (h : t<2) :
    diagnostic w d t 2=run base t 2 := by
  rw [diagnostic,install]
  rcases show t=0 ∨ t=1 by omega with rfl|rfl
  · exact east w 0 2 (by decide)
  rw [trial,prep,altered,alter,if_neg (by decide)]
  exact east w 1 2 (by decide)

theorem response (w : Word) (d : Edits) (h : ∀i,i<t → delivered w d i=false) :
    diagnostic w d (t+2) 2=(run base (t+2) 2 ^^ delivered w d t) := by
  rw [diagnostic,install,trial,prep,restored _ _ h,altered,cancel,sensed,carried,
    alter,if_neg (by decide),east _ _ _ (by decide)]
  rfl

theorem regular (h : free w d j) (l : t<answer j) :
    diagnostic w d t 2=run base t 2 := by
  by_cases a : t<2
  · exact short _ _ a
  rw [show t=t-2+2 by omega,response _ _ (fun i p => earlier h (by unfold answer at l;omega)),
    earlier h (by unfold answer at l;omega),Bool.xor_false]

theorem quiet (h : free w d j) (l : t<answer j) : ¬loss (diagnostic w d) t := by
  rintro ⟨b,a⟩
  apply a
  exact (regular h l).trans ((steady t b).trans (regular h (by omega)).symm)

theorem signal (h : free w d j) (l : 0<j) :
    loss (diagnostic w d) (answer j) ↔ updated w d j=true := by
  have a : 14≤answer j := by unfold answer tick;omega
  have p : diagnostic w d (answer j) 2=(run base (answer j) 2 ^^ updated w d j) := by
    rw [answer,response _ _ (fun _ b => earlier h b),deliver]
  rw [loss,and_iff_right a,p,regular h (by omega),←steady _ a]
  cases run base (answer j) 2 <;> cases updated w d j <;> decide

theorem taps (h : free w d j) :
    let r := diagnostic w d
    let t := tick j
    (!r t 0)=symbol w j ∧ r (t+1) 1=(symbol w j ^^ (d j).1) := by
  dsimp only
  have b : prep (ideal w 0) d (tick j)=ideal w (tick j) :=
    restored _ _ (fun i l => earlier h l)
  have q : trial (ideal w 0) d (tick j)=prep (ideal w 0) d (tick j) := by
    rw [show tick j=14*j+9+1 by unfold tick;omega,prep,trial,
      show (editAt d (14*j+9)).2=false by rw [editAt,if_neg (by omega)],unchanged]
  rw [diagnostic,install,q,b,zero,atTick,trial,b,altered,alter,if_pos rfl,east _ _ _ (by decide),
    atTick,editAt,if_pos (by unfold tick;omega),show tick j/14=j by unfold tick;omega]
  have a : run base (tick j) 0=true := pulse j 10 0 (by decide)
  have c : run base (tick j+1) 1=false := pulse j 11 1 (by decide)
  rw [a,c]
  simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Clave
