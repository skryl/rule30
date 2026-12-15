import Rule30.HiddenTileLarchSender

/-! Relocate the sender so the detector rays are always −1 and 0.
Each actual start row is finite between two blank exterior words. -/
namespace Rule30.HiddenTile.Larch
open Difference.Pivot.Port (Card)
open Fir (view)
open Yew (ray stride outlet panel)
open Ruler (frame)

def address (w k : Nat) := stride (span w k)
def identity : Card := ⟨false,true⟩
def source (w k : Nat) := panel identity (mount (span w k))
def code (w k : Nat) : Encoding where
  left := ⟨[false],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := -↑w
  data cs := List.ofFn fun i : Fin (w+address w k+2) =>
    let j : Int := -↑w+↑i.val-↑(address w k)
    if j<0 then source w k j else if j=0 then cs.head?.getD false else true
def board (w k : Nat) (b : Bool) := (code w k).row [b]
def transmitter (x : Row) (w k : Nat) := view x (address w k)
def Base (x : Row) (b : Bool) (w k : Nat) :=
  x 0=b ∧ ∀i,-↑(w+address w k:Nat)≤i → i<0 → x i=source w k i

variable {x : Row} {b : Bool} {w k : Nat}

theorem identity.use (b : Bool) : identity.use b=b := by cases b <;> rfl

theorem installed (w k : Nat) (b : Bool) :
    Base (transmitter (board w k b) w k) b w k := by
  have f (i : Int) (l : -↑(w+address w k:Nat)≤i) (h : i≤0) :
      transmitter (board w k b) w k i=if i<0 then source w k i else b := by
    rw [transmitter,view,board,Encoding.row]
    simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn,
      List.head?_cons,Option.getD_some]
    split
    · omega
    split
    · rw [show -↑w+↑(↑(address w k)+i- -↑w).toNat-↑(address w k)=i by omega]
      split
      · rfl
      rw [if_pos (by omega)]
    omega
  exact ⟨(f 0 (by omega) (by omega)).trans (if_neg (by omega)),
    fun i l h => (f _ l (by omega)).trans (if_pos h)⟩

theorem literal (w k : Nat) :
    Mast.flip (board w k false) (address w k)=board w k true := by
  funext i
  by_cases e : i=↑(address w k)
  · have a (s : Bool) : board w k s (address w k)=s := by
      simpa only [transmitter,view,Int.add_zero] using (installed w k s).1
    rw [e,Mast.flip,if_pos rfl,a,a]
    rfl
  rw [Mast.flip,if_neg e,board,board,Encoding.row,Encoding.row]
  simp only [code,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rfl
  split
  · rw [if_neg (show -↑w+↑(i- -↑w).toNat-↑(address w k)≠0 by omega)]
    rw [if_neg (show -↑w+↑(i- -↑w).toNat-↑(address w k)≠0 by omega)]
  rfl

theorem Base.send (g : Base x b w k) :
    Sent (outlet x) b w k ∧ Spruce.Window (Oak.window x) b := by
  let z := Yew.graft x (source w k)
  have e : Yew.Entry z b identity (mount (span w k)) :=
    ⟨g.1,fun _ h => if_pos h⟩
  have a : ∀i≥ -↑(w+address w k:Nat),x i=z i := by
    intro i l
    unfold z Yew.graft
    split
    · exact g.2 _ l (by assumption)
    rfl
  have h := e.emits
  have v := e.ready.window
  rw [identity.use] at h v
  have c (i : Int) (l : ray (span w k)+1-↑w≤i) : outlet x i=outlet z i := by
    rw [outlet,outlet,view,view]
    apply light_cone
    intro j p _
    exact a j (by unfold address;rw [Int.natCast_add,stride.eq];omega)
  refine ⟨⟨fun i l u => (c _ l).trans (h.1 _ u),?_⟩,?_⟩
  · intro i l
    rw [c _ (by unfold ray;omega)]
    exact h.2 _ l
  intro i l
  rw [Oak.window,Ash.tape,←v _ l,Elm.arrive,Elm.arrive,view,view,view,view]
  apply light_cone
  intro j p _
  exact a _ (by unfold address stride;omega)

theorem home (x : Row) (w k : Nat) :
    receiver (outlet (transmitter x w k)) w k=frame x 12965 := by
  funext i
  rw [receiver,outlet,transmitter,Fir.view_run,view,view,view,frame,address,stride.eq]
  congr 1;omega

end Rule30.HiddenTile.Larch
