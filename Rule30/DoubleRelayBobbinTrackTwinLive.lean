import Rule30.DoubleRelayBobbinTrackTwin

/-! Exact time to first empty and width at every instruction boundary. Positive decrements leave width fixed. A zero test inserts exactly one recovery letter. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Twin
open Weave.Counter (Program Move Path Safe)
set_option Elab.async false

namespace Live

variable {Q : Type}

def delta (p : Program Q) (s : Two.Config Q) :=
  let n := value s (axis (p s.pc))
  if mode (p s.pc)=.prefix then (if n=0 then 1 else 0) else 2*2^n

theorem twice_length (d : Bool) (u : Bank) :
    (twice d u).length=u.length+size d u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [twice,List.flatMap_cons,List.length_append,←twice,ih,size_cons]
    cases e : hit d a <;> simp [duplicate,e] <;> omega

theorem halve_length (d b : Bool) (u : Bank) : (halve d b u).length=u.length := by
  induction u generalizing b with
  | nil => rfl
  | cons a u ih => simp [halve,ih]

theorem growth (p : Program Q) (s : Two.Config Q) (w : List (Cell Q))
    (h : Holds s w) (n : ¬Two.stopped p s) :
    (advance p w).length=w.length+delta p s := by
  obtain ⟨u,v,a,b,rfl⟩ := h
  have z : mode (p s.pc)=.localStep ∨ mode (p s.pc)=.prefix := by
    unfold Two.stopped at n
    cases g : p s.pc <;> first | exact Or.inl rfl | exact Or.inr rfl | contradiction
  rw [advance,loadedKind,delta]
  rcases z with h|h
  · rw [h,if_neg (by decide),(increment p s.pc u v (same a b _) h).step]
    simp only [load,List.length_append,List.length_map,List.length_cons,twice_length,
      a _,b _,if_neg (show Kind.localStep≠.prefix by decide)]
    omega
  have x := split p s.pc u v (same a b _) h
  dsimp only at x
  rw [tested a] at x
  rw [h,if_pos rfl,x.step,(release ..).step]
  by_cases e : value s (axis (p s.pc))=0 <;>
    simp [load,finish,e,halve_length] <;> omega

def rounds (p : Program Q) (s : Two.Config Q) : Nat → Nat
  | 0 => 0
  | n+1 => duration p s + rounds p (Two.step p s) n

def extra (p : Program Q) (s : Two.Config Q) : Nat → Nat
  | 0 => 0
  | n+1 => delta p s + extra p (Two.step p s) n

def LiveUntil (p : Program Q) (s : Two.Config Q) (n : Nat) :=
  ∀j,j<n → ¬Two.stopped p (iterateSource (Two.step p) s j)

theorem bounds (p : Program Q) (s : Two.Config Q) (n : Nat) :
    n ≤ rounds p s n ∧ rounds p s n ≤ 2*n := by
  induction n generalizing s with
  | zero => simp [rounds]
  | succ n ih =>
    have := ih (Two.step p s)
    have := short p s
    rw [rounds]
    omega

theorem measure (p : Program Q) (s : Two.Config Q) (w : List (Cell Q)) (n : Nat)
    (h : Holds s w) (e : LiveUntil p s n) :
    let v := iterateSource (Track.step (controller p)) w (rounds p s n)
    Holds (iterateSource (Two.step p) s n) v ∧ v.length=w.length+extra p s n := by
  dsimp only
  induction n generalizing s w with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    have l : ¬Two.stopped p s := e 0 (by omega)
    have g := ih _ _ (instruction p s w h l).1 (fun j b => e (j+1) (by omega))
    rw [growth p s w h l] at g
    have join (i j : Nat) :
        iterateSource (Track.step (controller p)) w (i+j)=
        iterateSource (Track.step (controller p))
          (iterateSource (Track.step (controller p)) w i) j := by
      clear h g
      induction i generalizing w with
      | zero => rw [Nat.zero_add];rfl
      | succ i ih => rw [Nat.succ_add,iterateSource];exact ih _
    rw [rounds,join,command p s w h,extra,←Nat.add_assoc,iterateSource]
    exact g

theorem first (p : Program Q) (s : Two.Config Q) (n : Nat)
    (e : LiveUntil p s n) (z : Two.stopped p (iterateSource (Two.step p) s n)) (t : Nat) :
    iterateSource (Track.step (controller p)) (compact s) t=[] ↔ rounds p s n<t := by
  have v := (measure p s _ n (loaded s) e).1
  let c := controller p
  have join (w : List (Cell Q)) (i j : Nat) :
      iterateSource (Track.step c) w (i+j)=
        iterateSource (Track.step c) (iterateSource (Track.step c) w i) j := by
    induction i generalizing w with
    | zero => rw [Nat.zero_add];rfl
    | succ i ih => rw [Nat.succ_add,iterateSource];exact ih _
  have empty (i : Nat) : iterateSource (Track.step c) [] i=[] := by
    induction i with | zero => rfl | succ i ih => exact ih
  constructor
  · intro a
    apply Classical.byContradiction
    intro j
    apply occupied v
    rw [show rounds p s n=t+(rounds p s n-t) by omega,join,a,empty]
  intro b
  rw [show t=rounds p s n+((t-rounds p s n-1)+1) by omega,join,iterateSource,
    (done p _ _ v z).step,empty]

end Live

end Rule30.DoubleRelay.Bobbin.Track.Twin
