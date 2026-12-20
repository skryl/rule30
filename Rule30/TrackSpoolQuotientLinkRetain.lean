import Rule30.TrackSpoolQuotientLinkRevisit

/-!
At any visit erase one generated first marker in a pair slot. All
later returns to that physical ray recover the edited value. The
second cell is absent on every one of those later visits as well.
No further edits, program plates or repeated input copies are added.
-/
namespace Rule30.TrackSpool.Quotient.Link.Memory
open Grid.Revisit.PhaseCounter
open HiddenTile.Register (detector)
open LampStop.Octave (origin)

variable {w : Tape} {u v : List Cell}

theorem coord (h : Present w u v) :
    time false w.length u.length=tickAt w.length u.length ∧
    loc false w.length u.length=site w.length v.length ∧
    time true w.length u.length=tickAt w.length u.length+7104 ∧
    loc true w.length u.length=site w.length v.length-2448 := by
  have e := congrArg List.length h.1
  rw [strip_size,List.length_append,List.length_cons] at e
  simp only [time,delay,loc,gap,if_true,Bool.false_eq_true,if_false,site,port,
    tickAt,Link.begin,origin]
  omega

def erased (w : Tape) (i l m : Nat) :=
  Wheel.Edit.flip (run (visit (board w) w.length m) (tickAt w.length i)) (site w.length l)

theorem single (w : Tape) (i l m : Nat) (j : Int) :
    erased w i l m j≠run (visit (board w) w.length m) (tickAt w.length i) j ↔
    j=site w.length l := by
  rw [erased,Wheel.Edit.flip,HiddenTile.Cascade.set]
  by_cases h : j=site w.length l <;> simp [h]

theorem sizes (h : Present w u v) :
    tickAt w.length u.length≤duration w.length ∧
    -(depth w.length:Int)≤site w.length v.length-2448-↑(tickAt w.length u.length+7104:Nat) := by
  have e := congrArg List.length h.1
  rw [strip_size,List.length_append,List.length_cons] at e
  obtain ⟨_,_,f,g⟩ := coord h
  have b := bound true w.length u.length (by omega)
  rw [f,g] at b
  exact ⟨by omega,b.2⟩

theorem within (h : Present w u v) (m : Nat) :
    Pulse.Blank (erased w u.length v.length m) (reach w.length) := by
  obtain ⟨l,k⟩ := sizes h
  have e := congrArg List.length h.1
  rw [strip_size,List.length_append,List.length_cons] at e
  have r : site w.length v.length≤start w.length := by
    simp only [site,port,start,origin,slots];omega
  intro j d
  have y := same (room w) m
  rw [erased,Wheel.Edit.flip,HiddenTile.Cascade.set,if_neg (by
    unfold reach cutoff at d;omega)]
  have z : Pulse.Blank (visit (board w) w.length m) (cutoff w.length) := by
    intro i g
    rw [y _ (by omega)]
    exact blank w _ g
  have o := Pulse.front z (tickAt w.length u.length) (j-↑(tickAt w.length u.length:Nat))
    (by unfold reach at d;omega)
  rw [Pulse.cell,show j-↑(tickAt w.length u.length:Nat)+↑(tickAt w.length u.length:Nat)=j
    by omega] at o
  exact o

theorem kept (h : Present w u v) (m d : Nat) :
    let n := w.length
    let t := tickAt n u.length
    let j := site n v.length
    let x := visit (board w) n (m+d)
    let z := visit (erased w u.length v.length m) n d
    run x t j=true ∧ run x (t+7104) (j-2448)=true ∧
      z j=false ∧ run z 7104 (j-2448)=false := by
  dsimp only
  obtain ⟨_,k⟩ := sizes h
  rw [cycle (room w) _ _ _ (by omega),cycle (room w) _ _ _ k,
    same (within h m) _ _ (by omega),cycle (within h m) _ _ _ (by omega)]
  obtain ⟨a,b⟩ := h.normal_pair
  refine ⟨a,b,?_,?_⟩
  · rw [erased,Wheel.Edit.flip,HiddenTile.Cascade.set,if_pos rfl,
      cycle (room w) _ _ _ (by omega),a]
    rfl
  have s := h.shifted.1
  rw [trial,if_neg (by omega),Nat.add_sub_cancel_left] at s
  rw [←s]
  apply light_cone
  intro i lo hi
  rw [erased,altered,Tap.changed,pivot,←run_add,←tickAt,Wheel.Edit.flip,Wheel.Edit.flip,←site,
    HiddenTile.Cascade.set,HiddenTile.Cascade.set,
    cycle (room w) _ _ i (by omega),cycle (room w) _ _ _ (by omega)]

end Rule30.TrackSpool.Quotient.Link.Memory
