import Rule30.ForwardSliceStep

/-!
Exact bounded interpretation of one pass. Depth n is a trial
bound on the input stream. No end position, list of launches or
program payload is an argument of the trial.
-/
namespace Rule30.ForwardSlice
open Rotor.Front.Pair.Compass
open Queue (code panel data stop)
open Pulse (Word)
open CTS (Program Config initial next)
open ForwardQueue (goal Within)

variable {p : Program} {w : Word} {v : Config p} {f : Source} {c : Control} {a : Nat}

theorem firstHit (p : Program) (j k : Nat) :
    depth p (j+2)≤depth p (j+3*k+2) := by
  cases k with
  | zero => simp
  | succ k => exact Nat.le_of_lt (farther p (by omega))

theorem silent {v : Config p} (e : v.tape.head?=none) (k : Nat) :
    iterateSource next v k=v := by
  have h : v.tape=[] := by
    cases z : v.tape with
    | nil => rfl
    | cons a t => simp [z] at e
  induction k with
  | zero => rfl
  | succ k ih => rw [iterateSource,show next v=v by rw [next,h],ih]

theorem Tracks.steps (h : Tracks w c v) (g : genuine p w f) (m : Option Nat)
    (u : a≤depth p (c.head+1)) (n : Nat) :
    check (device p) f m (.waiting c) a n=true ↔
      ∃ k, depth p (c.head+3*k+2)≤n ∧ goal m (iterateSource next v k) := by
  induction hq : n+1-a using Nat.strongRecOn generalizing a c v with
  | ind q ih =>
    have z : Resolved w v (report p f c) := h.resolved g
    have v' := farther p (by omega : c.head+1<c.head+2)
    have bnd := g.outcome m u n
    dsimp only at bnd
    rw [bnd,z.correct]
    cases e : (report p f c).2 with
    | none =>
      have d : v.tape.head?=none := z.head.symm.trans e
      simp only [resume,e,inactive,Bool.false_eq_true,or_false]
      constructor
      · rintro ⟨l,b⟩
        exact ⟨0,l,b⟩
      rintro ⟨k,l,b⟩
      exact ⟨Nat.le_trans (firstHit ..) l,by rwa [silent d] at b⟩
    | some b =>
      have r := z.next e
      have j : ((report p f c).1.move (device p) b).head=c.head+3 := by
        rw [(Control.shift _ _ _ 0).2.1,show (report p f c).1.head=c.head from future ..]
      simp only [resume,e]
      constructor
      · rintro ⟨l,b'|y⟩
        · exact ⟨0,l,b'⟩
        have w := ih _ (by omega : n+1-(depth p (c.head+2)+1)<q)
          r (follows p f c b) rfl
        obtain ⟨k,k',d⟩ := w.mp y
        rw [j] at k'
        exact ⟨k+1,by rwa [show c.head+3*(k+1)+2=c.head+3+3*k+2 by omega],d⟩
      rintro ⟨k,l,b'⟩
      have p' := Nat.le_trans (firstHit ..) l
      refine ⟨p',?_⟩
      cases k with
      | zero => exact .inl b'
      | succ k =>
        have w := ih _ (by omega : n+1-(depth p (c.head+2)+1)<q)
          r (follows p f c b) rfl
        exact .inr (w.mpr ⟨k,by rwa [j,show c.head+3+3*k+2=c.head+3*(k+1)+2 by omega],b'⟩)

theorem genuine.checked (g : genuine p w f) (m : Option Nat) (n : Nat) :
    trial p.size (data p).length f m n=true ↔
      ∃ k, depth p (3*k+2)≤n ∧ goal m (iterateSource next (CTS.initial p w) k) := by
  rw [trial,g.program]
  have z : (data p).length+1≤depth p (start.head+1) :=
    Nat.le_of_lt (boundary p _).1
  simpa only [start,Nat.zero_add] using (initialTrack p w).steps g m z n

theorem genuine.byDepth (g : genuine p w f) (m : Option Nat) (n : Nat) :
    trial p.size (data p).length f m (depth p (3*n+2))=true ↔
      Within m (CTS.initial p w) n := by
  rw [g.checked,Within]
  apply exists_congr
  intro k
  apply and_congr_left
  intro _
  constructor
  · intro h
    by_cases u : k≤n
    · exact u
    exact False.elim ((Nat.not_lt_of_le h) (farther p (by omega)))
  intro h
  rcases Nat.eq_or_lt_of_le h with e|l
  · rw [e]
    exact Nat.le_refl _
  exact Nat.le_of_lt (farther p (by omega))

theorem genuine.exact (g : genuine p w f) (m : Option Nat) :
    Halts next (goal m) (CTS.initial p w) ↔
      ∃ n, trial p.size (data p).length f m n=true := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,(g.byDepth m n).mpr ⟨n,Nat.le_refl _,h⟩⟩
  rintro ⟨n,h⟩
  obtain ⟨u,_,b⟩ := (g.checked m n).mp h
  exact ⟨u,b⟩

end Rule30.ForwardSlice
