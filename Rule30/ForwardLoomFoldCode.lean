import Rule30.ForwardLoomFoldClock

/-! One external age-zero reader identifies any original raw
word of a given length, without a promise about its contents. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (comparison)
open Rotor.Front.Pair.Compass.Queue (launch)
open Cadence (Flags Window)

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w :=
    let n := readSize w.length
    List.ofFn fun i : Fin (extent n) => board n w (site 0+↑i.val)

variable (n : Nat) {w v : Word}

theorem installed (u : 0<n) (h : w.length=size n) : code.row w=board n w := by
  funext a
  rw [Encoding.row]
  dsimp only [code]
  rw [h,recover]
  split
  · rename_i d
    rw [(opening n w h u).armed.1 _ d]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(a-site 0).toNat=a by omega]
  rename_i d
  rw [List.length_ofFn] at d
  rw [blank _ _ _ (by omega)]
  simp [Watched.code,Period.read]

theorem window (u : 0<n) (h : w.length=size n) :
    Window (code.row w) (ticks n w) (address n w) := by
  rw [installed n u h]
  exact opening n w h u

theorem reverse (u : 0<n) (h : w.length=size n) (v : Word) (l : v.length≤size n) :
    let q := mount n
    (q.ref0 (selected n)).parse (q.view (code.row w)) 0 v=true ↔ w=v := by
  rw [installed n u h]
  exact original n w h u v l

theorem faithful (u : 0<n) (h : w.length=size n) (l : v.length=size n)
    (e : code.row w=code.row v) : w=v := by
  have g := reverse n u h v (Nat.le_of_eq l)
  rw [e] at g
  exact g.mp ((reverse n u l v (Nat.le_of_eq l)).mpr rfl)

theorem linked {b c : Nat} {s : Flags} (h : Valid n b s) (l : c≤n) (a : b≤c) :
    code.row (input n b c s)=Ruler.frame (commonRow n) (elapsed n (input n b c s)) :=
  (installed n (h.positive n) (lengthIn n h l)).trans (sameBoard n h l a)

theorem separate (u : 0<n) (h : w.length=size n) (l : v.length=size n)
    (e : sorted n w≠sorted n v) :
    ticks n w≠ticks n v ∧ pin n w≠pin n v ∧ report n w≠report n v := by
  have a : elapsed n w≠elapsed n v := by
    intro g
    have p : launch 0 (sorted n w)=launch 0 (sorted n v) := Nat.eq_of_mul_eq_mul_left (positive n) g
    apply e
    apply (comparison 0 ..).mp
    rw [p]
  have := sum n u h;have := sum n u l
  have := geometry n w h u;have := geometry n v l u
  omega

end Rule30.ForwardLoom.Fold
