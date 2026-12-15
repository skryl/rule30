import Rule30.HiddenTileWillowAlarm

/-! The length is affine in the number of jobs. The background,
the detector word and the observation site do not vary. -/
namespace Rule30.HiddenTile.Willow
open Fir (view)
open Two.Feedback.Five (packet)
open Rotor.Front.Pair.Compass (bit)

def center (n : Nat) := loss n+(-Elm.site (finish n)).toNat
def board (qs : List Job) (i : Slot) (p : Test) :=
  view (start qs i p) (-↑(center qs.length))
def install (jobs : List Bool → List Job) (i : Slot) (p : Test) : Encoding where
  left := Oak.left
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := List.ofFn fun k : Fin (center (jobs w).length+8) => board (jobs w) i p k.val

theorem length_bound (n : Nat) : center n+8≤101239+3104*n := by
  have h := Elm.range (finish n)
  unfold center loss
  unfold finish at *
  omega

theorem origin (n : Nat) : (center n:Int)=↑(loss n)-Elm.site (finish n) := by
  have h := Elm.range (finish n)
  unfold center
  omega

attribute [local irreducible] center

theorem original (qs : List Job) (i : Slot) (p : Test) :
    view (board qs i p) (center qs.length)=start qs i p := by
  funext j
  rw [board,view,view]
  congr 1
  omega

theorem runBoard (qs : List Job) (i : Slot) (p : Test) :
    run (board qs i p)=Elm.look (run (centered (start qs i p) qs.length)) (finish qs.length) := by
  funext u j
  rw [board,Fir.view_run,Elm.look,centered,Fir.view_run,view,view,view,origin]
  congr 1
  omega

theorem measured (qs : List Job) (i : Slot) (p : Test) :
    Recorded (run (board qs i p)) qs.length (p (eval qs i)) := by
  rw [runBoard]
  exact record (initial qs i p).output.station

theorem external (qs : List Job) (i : Slot) (p : Test) (j : Int) (h : j<0) :
    board qs i p j=Oak.left.read (0-j-1).toNat := by
  have v := (initial qs i p).output.clock (u:=0) (j:=j) (by omega) (by omega)
  rw [Oak.left_read]
  rw [←runBoard] at v
  exact v.trans (bit.same (by omega))

theorem blank (i : Slot) {j : Nat} (l : 8≤j) : (packet (encode i)).testBit j=false := by
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    ((by decide : ∀i : Slot,packet (encode i)<2^8) i) (Nat.pow_le_pow_right (by decide) l))

theorem prepared (jobs : List Bool → List Job) (i : Slot) (p : Test) (w : List Bool) :
    (install jobs i p).row w=board (jobs w) i p := by
  funext j
  rw [Encoding.row]
  simp only [install,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (external _ _ _ _ (by assumption)).symm
  split
  · rw [show (↑(j-0).toNat:Int)=j by omega]
  simp [Period.read,board,view,start,show ¬-(↑(center (jobs w).length):Int)+j<0 by omega,
    blank i (j:=(-(↑(center (jobs w).length):Int)+j).toNat) (by omega)]

end Rule30.HiddenTile.Willow
