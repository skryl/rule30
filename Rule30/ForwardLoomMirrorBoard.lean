import Rule30.ForwardLoomMirrorChain

/-! One fixed observation site for any number of tests or jobs.
The left period, right period and patch origin never change. -/
namespace Rule30.ForwardLoom.Mirror
open HiddenTile
open Rotor.Front.Pair.Compass (bit)
open Ash (period)
open Fir (view)

def loc (n q : Nat) := Elm.site (atTime n q)
def board (n : Nat) (vs : List Test) := view (field n vs) (loc n vs.length)
def size (n q : Nat) := (entry q+957-loc n q).toNat

def encode (raw : List Bool → List Test) (jobs : List Bool → Nat) : Encoding where
  left := Oak.left
  right := ⟨[false],by decide⟩
  start _ := 0
  data w := List.ofFn fun i : Fin (size (jobs w) (raw w).length) =>
    board (jobs w) (raw w) i.val

variable {vs : List Test} {n k : Nat}

theorem external (n : Nat) (h : vs.length≤count vs) (i : Int) (l : i<0) :
    board n vs i=Oak.left.read (0-i-1).toNat := by
  have v := (output n h).clock (u:=0) (j:=i) (by omega) (by omega)
  rw [Oak.left_read]
  exact v.trans (bit.same (by omega))

theorem installed (raw : List Bool → List Test) (jobs : List Bool → Nat) (w : List Bool)
    (h : (raw w).length≤count (raw w)) :
    (encode raw jobs).row w=board (jobs w) (raw w) := by
  funext i
  rw [Encoding.row]
  simp only [encode,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  split
  · exact (external _ h _ (by assumption)).symm
  split
  · rw [show (↑(i-0).toNat:Int)=i by omega]
  have l : entry (raw w).length+957≤loc (jobs w) (raw w).length+i := by
    unfold size at *
    omega
  simp [Period.read,board,view,field,quiet _ _ l]

theorem original (n : Nat) (vs : List Test) :
    view (board n vs) (-loc n vs.length)=field n vs := by
  funext i
  rw [board,view,view,show loc n vs.length+(-loc n vs.length+i)=i by omega]

theorem orbit (n : Nat) (vs : List Test) :
    run (board n vs)=Elm.look (run (field n vs)) (atTime n vs.length) := by
  funext u
  rw [board,Fir.view_run]
  rfl

theorem signal (n : Nat) (h : vs.length≤count vs) :
    Report (run (board n vs)) (atTime n vs.length) (high vs) := by
  rw [orbit]
  exact report (long _ _) (output n h).station

theorem physical (h : vs.length≤count vs) (l : k≤n) :
    let p := -loc n vs.length
    run (board n vs) (cutoff vs.length+(period*k+8642)) (p-7958)=high vs ∧
    run (board n vs) (cutoff vs.length+(period*k+8740)) (p-7865)=high vs := by
  have z := cells h l
  rw [←original n vs,Fir.view_run,Fir.view_run,view,view] at z
  exact z

theorem result (h : vs.length≤count vs) (l : k≤n) :
    (Elm.detector.eventually (board n vs) ↔ Cedar.occupied (rack n vs k)) ∧
    (Elm.alarm (run (board n vs)) ↔ Cedar.occupied (rack n vs k)) := by
  have z := signal n h
  rw [(relay h l).2]
  exact ⟨z.1.2.1,z.1.1⟩

end Rule30.ForwardLoom.Mirror
