import Rule30.LampStopBankHighRun
import Rule30.LampStopBankProbe

/-!
At an arbitrary cut with a cleared low register, a single
generated high cell can affect the rest of the strip. No
replacement script, second scan, or source answer is supplied.
-/
namespace Rule30.LampStop.Bank.High
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2400000

def tick (i : Nat) := stamp i+64
def site (n l : Nat) := port n l+1
def trial (x : Row) (n i l t : Nat) :=
  if t<tick i then run x t
  else run (Wheel.Edit.flip (run x (tick i)) (site n l)) (t-tick i)

theorem only (x : Row) (n i l : Nat) (j : Int) :
    trial x n i l (tick i) j≠run x (tick i) j ↔ j=site n l := by
  rw [trial,if_neg (by omega),Nat.sub_self,run,Wheel.Edit.flip,HiddenTile.Cascade.set]
  by_cases h : j=site n l <;> simp [h]

theorem encode (b : Bool) : Wheel.Alternate.start b=pack ⟨false,b⟩ := by
  cases b <;> rfl

theorem lowZero (p : Q) (z : p.lo=false) : pack p=Wheel.Alternate.start p.hi := by
  rw [encode,←z]

variable {x : Row} (q : Q) (u v : List Action) (f : Q → Bool)
  (h : ∀r<cut (u++v).length,x r=board q (u++v) f r)
  (z : (scan q u).lo=false)
include h z

theorem gate :
    let n := (u++v).length
    let b := (scan q u).hi
    run x (tick u.length) (site n v.length)=b ∧
    ∀ t,detector.fires (trial x n u.length v.length t) ↔
      t=date n ∧ f (scan ⟨false,!b⟩ v)=true := by
  obtain ⟨a,w⟩ := openReady q u v f h
  rw [lowZero _ z] at a
  obtain ⟨op,r,d,l⟩ := nonempty v f
  have s := w
  rw [Wheel.west,total,d,Wheel.tape] at s
  have b := (Wheel.Alternate.slot a s).1
  rw [←run_add] at b
  refine ⟨b,?_⟩
  intro t
  rw [trial]
  split
  · rw [openFires _ _ _ h]
    have e := Bank.later u v
    simp only [tick,Bank.tick] at *
    simp only [show ¬t=date (u++v).length by omega,false_and]
  rw [port,←l] at a w
  rw [d] at w
  have g := Wheel.Alternate.trigger (t:=stamp u.length)
    (by rw [l,time,width,width,List.length_append,stamp];omega) a w (t-tick u.length)
  rw [←d,encode,trigger,l,Wheel.Alternate.changed,←run_add,←tick,Nat.sub_add_cancel (by omega)] at g
  exact g

theorem reread (e : v≠[]) :
    let n := (u++v).length
    observed (trial x n u.length v.length) n n 0=scan ⟨false,!(scan q u).hi⟩ v := by
  obtain ⟨a,w⟩ := openReady q u v f h
  rw [lowZero _ z] at a
  have p : 0<v.length := List.length_pos_iff.mpr e
  obtain ⟨op,r,d⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (by rw [count];omega : 0<(orders v).length))
  have l : r.length+1=8*v.length := by rw [←count,d,List.length_cons]
  rw [Wheel.west,total,script,d,List.cons_append,Wheel.tape,Wheel.tape_append] at w
  obtain ⟨_,b,g⟩ := Wheel.Alternate.slot a w
  obtain ⟨m,s⟩ := Wheel.flow b g
  have loc : port (u++v).length v.length-935-935*↑r.length=port (u++v).length 0 := by
    unfold port Wheel.origin width;omega
  have val : Wheel.execute r (op.apply (Wheel.Alternate.start (!(scan q u).hi)))=
      pack (scan ⟨false,!(scan q u).hi⟩ v) := by
    have g := act ⟨false,!(scan q u).hi⟩ v
    rw [d,Wheel.execute,←encode] at g
    exact g
  rw [loc,val] at m
  rw [←port,loc] at s
  obtain ⟨k,zs,d'⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (by rw [judge,Wheel.size];decide : 0<(judge f).length))
  rw [d',Wheel.tape] at s
  obtain ⟨a1,b1⟩ := (Wheel.Raw.active m s).shows
  have path : trial x (u++v).length u.length v.length (stamp (u++v).length+35)=
      run (run (run (Wheel.Alternate.changed (run x (stamp u.length)) (port (u++v).length v.length))
        2583) (2647*r.length)) 35 := by
    rw [trial,if_neg (by unfold tick stamp;rw [List.length_append];omega),
      ←run_add,←run_add,Wheel.Alternate.changed,←run_add,
      show stamp (u++v).length+35-tick u.length=2583+2647*r.length+35 by
        unfold tick stamp;rw [List.length_append];omega]
    rfl
  dsimp only [observed]
  rw [path,a1,b1,low,high]

end Rule30.LampStop.Bank.High
