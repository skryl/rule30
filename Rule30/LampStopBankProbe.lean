import Rule30.LampStopBankEast

/-!
An edited broadcast mark controls the low input of the entire
following strip. The altered accumulated pair is visible at the
end of the strip. The result survives arbitrary east extensions.
-/
namespace Rule30.LampStop.Bank
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action)
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2400000

def observed (y : Nat → Row) (n i l : Nat) : Q :=
  let z := y (stamp i+35)
  let j := port n l
  ⟨z (j+34),z (j+33)⟩

variable {x : Row} (q : Q) (u v : List Action) (f : Q → Bool)
  (h : ∀r<cut (u++v).length,x r=board q (u++v) f r)
include h

theorem gate :
    let p := scan q u
    let j := site (u++v).length v.length
    run x (tick u.length) j=p.lo ∧ run x (tick u.length) (j+1)=(!p.hi) ∧
    ∀ t,detector.fires (trial x (u++v).length u.length v.length t) ↔
      t=date (u++v).length ∧ f (scan (swapped p) v)=true := by
  obtain ⟨a,w⟩ := openReady q u v f h
  obtain ⟨op,r,d,l⟩ := nonempty v f
  have s := w
  rw [Wheel.west,total,d,Wheel.tape] at s
  obtain ⟨b,g,_⟩ := Wheel.Edit.slot a s
  rw [←run_add,low] at b
  rw [←run_add,←Bool.not_not ((pack (scan q u)).val.testBit 1),high] at g
  dsimp only [site,tick]
  rw [show port (u++v).length v.length-3+1=port (u++v).length v.length-2 by omega]
  refine ⟨b,g,?_⟩
  intro t
  rw [trial]
  split
  · rw [openFires _ _ _ h]
    have e := later u v
    simp only [show ¬t=date (u++v).length by omega,false_and]
  rw [port,←l] at a w
  rw [d] at w
  have z := Wheel.Edit.trigger (t:=stamp u.length)
    (by rw [l,time,width,width,List.length_append,stamp];omega) a w (t-tick u.length)
  rw [←d,swap,trigger,l,Wheel.Edit.changed,←run_add,←tick,Nat.sub_add_cancel (by omega)] at z
  exact z

theorem reread (e : v≠[]) :
    let n := (u++v).length
    observed (trial x n u.length v.length) n n 0=scan (swapped (scan q u)) v := by
  obtain ⟨a,w⟩ := openReady q u v f h
  have z : 0<v.length := List.length_pos_iff.mpr e
  obtain ⟨op,r,d⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (by rw [count];omega : 0<(orders v).length))
  have l : r.length+1=8*v.length := by rw [←count,d,List.length_cons]
  rw [Wheel.west,total,script,d,List.cons_append,Wheel.tape,Wheel.tape_append] at w
  obtain ⟨_,_,b,g⟩ := Wheel.Edit.slot a w
  obtain ⟨m,s⟩ := Wheel.flow b g
  have loc : port (u++v).length v.length-935-935*↑r.length=port (u++v).length 0 := by
    unfold port Wheel.origin width;omega
  have val : Wheel.execute r (op.apply (Wheel.Edit.control (pack (scan q u))))=
      pack (scan (swapped (scan q u)) v) := by
    have g := act (swapped (scan q u)) v
    rw [d,Wheel.execute,←swap] at g
    exact g
  rw [loc,val] at m
  rw [←port,loc] at s
  obtain ⟨k,zs,d'⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (by rw [judge,Wheel.size];decide : 0<(judge f).length))
  rw [d',Wheel.tape] at s
  obtain ⟨a1,b1⟩ := (Wheel.Raw.active m s).shows
  have path : trial x (u++v).length u.length v.length (stamp (u++v).length+35)=
      run (run (run (Wheel.Edit.changed (run x (stamp u.length)) (port (u++v).length v.length))
        2530) (2647*r.length)) 35 := by
    rw [trial,if_neg (by unfold tick stamp;rw [List.length_append];omega),
      ←run_add,←run_add,Wheel.Edit.changed,←run_add,
      show stamp (u++v).length+35-tick u.length=2530+2647*r.length+35 by
        unfold tick stamp;rw [List.length_append];omega]
    rfl
  dsimp only [observed]
  rw [path,a1,b1,low,high]

end Rule30.LampStop.Bank
