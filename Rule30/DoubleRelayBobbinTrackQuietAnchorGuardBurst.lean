import Rule30.DoubleRelayBobbinTrackQuietAnchorGuardCommand

/-! The first six contacts can all be reversed on a single trajectory.
None of these edits can reach the seventh contact. Its ray carries
all subsequent repetitions at the same orientation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
set_option Elab.async false

def rail (k : Nat) (i : Index) := clock.tap (source k i+1)

def flipCell (y : Row) (a : Int) : Row := fun j => if j=a then !y j else y j

def burst (x : Row) (k : Nat) (s : Hands) (r : Nat) : Nat → Nat → Row
  | 0,t => run x t
  | n+1,t =>
    if l : n<7 then
      let i : Index := ⟨n,l⟩
      let u := stamp k s r i
      if u≤t then
        run (flipCell (burst x k s r n u) (rail k i+↑u)) (t-u)
      else burst x k s r n t
    else burst x k s r n t

theorem east (k : Nat) {i j : Index} (l : i<j) : rail k i<rail k j := by
  apply clock.decreasing
  have : i.val<j.val := l
  unfold source rank
  omega

theorem intact (x : Row) (k : Nat) (s : Hands) (r : Nat) {n : Nat} {i : Index}
    (l : n≤i.val) (t : Nat) (a : Int) (p : rail k i+↑t≤a) :
    burst x k s r n t a=run x t a := by
  induction n generalizing t a with
  | zero => rfl
  | succ n ih =>
    have h : n<7 := by omega
    let j : Index := ⟨n,h⟩
    let u := stamp k s r j
    rw [burst,dif_pos h]
    by_cases b : u≤t
    · have f : rail k j<rail k i := east k (i:=j) (j:=i) l
      have g : ∀z≥rail k i+↑u,
          flipCell (burst x k s r n u) (rail k j+↑u) z=run x u z := by
        intro z v
        rw [flipCell,if_neg (by omega)]
        exact ih (by omega) u z v
      have d := Ruler.same g (t-u) (a-↑(t-u)) (by omega)
      rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,←run_add,Nat.add_sub_of_le b] at d
      rw [if_pos b]
      exact d
    rw [if_neg b]
    exact ih (by omega) t a p

theorem before_edit (x : Row) (k : Nat) (s : Hands) (r : Nat) {n : Nat} (i : Index)
    (h : i.val<n) (l : n≤7) :
    let t := stamp k s r i
    burst x k s r n t (rail k i+↑t)= !sample x k s r i := by
  dsimp only
  induction n with
  | zero => omega
  | succ n ih =>
    have d : n<7 := l
    rw [burst,dif_pos d]
    by_cases e : n=i.val
    · subst n
      rw [if_pos (Nat.le_refl _),Nat.sub_self,run,flipCell,if_pos rfl,
        intact _ _ _ _ (i:=i) (Nat.le_refl _) _ _ (Int.le_refl _)]
      rfl
    have z : i<(⟨n,d⟩ : Index) := by change i.val<n;omega
    rw [if_neg (Nat.not_le_of_gt (ordered k s r z))]
    exact ih z (by omega)

theorem survives (c : Weave.Table) (w : Word) (j r n : Nat)
    (h : pulse (Weave.program c) (Weave.input w).length (board (Weave.input w)) j r=true) :
    let p := Weave.program c
    let a := Weave.input w
    let x := board a
    let k := visit p a.length x j
    let s := hands p a.length x k
    let y := burst x k s r 6
    (∀i : Index, i.val<6 → let t := stamp k s r i; y t (rail k i+↑t)=false) ∧
      (let u := repeatAt k s r n 6; y u (rail k 6+↑u)=true) := by
  let p := Weave.program c
  let a := Weave.input w
  let x := board a
  let k := visit p a.length x j
  let s := hands p a.length x k
  constructor
  · intro i hi
    have g := before_edit x k s r i hi (by decide)
    have e : sample x k s r i=true := (high c w j r i).trans h
    rw [e] at g
    exact g
  have g := intact x k s r (n:=6) (i:=6) (by decide) (repeatAt k s r n 6)
    (rail k 6+↑(repeatAt k s r n 6)) (Int.le_refl _)
  refine g.trans ?_
  rw [cycle]
  exact (high c w j (r+n) 6).trans (persistent c w h 0 _)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Guard
