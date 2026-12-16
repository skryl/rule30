import Rule30.TrackChimeDividerLatch

/-! No ray addresses are supplied to the network. Every fresh ray
runs the same latch and learns whether to install a writer only
when its first incoming pulse meets the local raw comparison. -/
namespace Rule30.TrackChime.Divider
open HiddenTile.Ivy.Fifo (Word line cursor)
set_option Elab.async false
set_option maxHeartbeats 300000

variable {p : CTS.Program} {w : Word} {z : Bus p} {i u : Nat}

theorem pass (h : Matches p w i z) (l : u<Sieve.duration p w i) :
    Matches p w i (shift p w u z) := by
  have y : (Sieve.lamp p w (stamp p w i) u).expired≠true := by
    intro e
    have := ((Sieve.report p w Drum.once i u).mp e).1
    omega
  have g : Train z.wire (stamp p w i) (span p w i) := h.1
  have eq : (shift p w u z).wire=z.wire := by
    funext t
    by_cases e : t<stamp p w i
    · simp [shift,leading h u t e,g.earlier e]
    simp only [shift,arrival h u t (by omega),if_neg y]
  refine ⟨by rw [eq];exact h.1,?_⟩
  intro t v
  rw [eq] at v
  have e : stamp p w i≤t := by
    obtain ⟨k,b⟩ := (g.2 t).mp v
    omega
  simp only [shift,arrival h u t e,if_neg y]

theorem later (p : CTS.Program) (w : Word) (i : Nat) :
    stamp p w i<stamp p w (i+1) := by
  have f := Ray.timing p w Drum.once i
  unfold stamp
  omega

theorem writer (h : Matches p w i z) :
    Matches p w (i+1) (shift p w (Sieve.duration p w i) z) := by
  let v := Sieve.duration p w i
  let f := gate p w v (p.rules (cursor p i)) (line p w i).head? z.wire
  have g : Train f (stamp p w (i+1)) (span p w (i+1)) := relay p w i h.1
  have eq : (shift p w v z).wire=f := by
    funext t
    by_cases e : t<stamp p w i
    · simp [shift,leading h v t e,g.earlier (Nat.lt_trans e (later p w i))]
    simp only [shift,v,f,arrival h _ t (by omega),endpoint,if_true,command]
  refine ⟨by rw [eq];exact g,?_⟩
  intro t e
  rw [eq] at e
  have a : stamp p w i≤t := by
    obtain ⟨k,b⟩ := (g.2 t).mp e
    have := later p w i
    omega
  simp only [shift,arrival h _ t a,endpoint,if_true]

variable (p : CTS.Program) (w : Word) (origin : Nat) (seed : Bus p)

def link : Nat → Bus p
  | 0 => seed
  | j+1 => shift p w (origin+j) (link j)

variable (g : Matches p w 0 seed) (b : origin≤Sieve.duration p w 0)
include g b

theorem covered (j : Nat) :
    ∃i,Matches p w i (link p w origin seed j) ∧ origin+j≤Sieve.duration p w i := by
  induction j with
  | zero => exact ⟨0,g,b⟩
  | succ j ih =>
    obtain ⟨i,v,l⟩ := ih
    rw [link]
    by_cases e : origin+j=Sieve.duration p w i
    · rw [e]
      have := Sieve.neverEarlier p w i
      exact ⟨i+1,writer v,by omega⟩
    exact ⟨i,pass v (by omega),by omega⟩

theorem full (i : Nat) :
    ∃j,Matches p w i (link p w origin seed j) ∧ origin+j=Sieve.duration p w i := by
  have arm (i j : Nat) (h : Matches p w i (link p w origin seed j))
      (v : origin+j≤Sieve.duration p w i) :
      ∃k,Matches p w i (link p w origin seed k) ∧ origin+k=Sieve.duration p w i := by
    have a (d : Nat) (l : origin+j+d≤Sieve.duration p w i) :
        Matches p w i (link p w origin seed (j+d)) := by
      induction d with
      | zero => exact h
      | succ d ih =>
        rw [←Nat.add_assoc,link]
        exact pass (ih (by omega)) (by omega)
    exact ⟨_,a (Sieve.duration p w i-(origin+j)) (by omega),by omega⟩
  induction i with
  | zero => exact arm 0 0 g b
  | succ i ih =>
    obtain ⟨j,v,e⟩ := ih
    have := Sieve.neverEarlier p w i
    apply arm (i+1) (j+1) _ (by omega)
    rw [link,e]
    exact writer v

end Rule30.TrackChime.Divider
