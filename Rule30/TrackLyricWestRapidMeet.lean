import Rule30.TrackLyricWestRapidGate

/-! Earlier columns in a command read 00. All intervening ticks
therefore preserve the strobe and no earlier tick can report. -/
namespace Rule30.TrackLyric.West.Rapid
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200

def atB (p : CTS.Program) (f : Nat → Bool) (q i : Nat) (live : Bool) :=
  ready p f ⟨q,live,false⟩ (date p q i (shift live))
def start (p : CTS.Program) (f : Nat → Bool) (q : Nat) (live : Bool) := atB p f q 0 live

variable {p : CTS.Program} {f : Nat → Bool} {t s q i j d r k : Nat}
  {c : Mark} {live a b : Bool} {w v : Word}

theorem stageLe (a : d≤r) : date p q i d≤date p q i r := by
  rcases Nat.eq_or_lt_of_le a with rfl|e
  · exact Nat.le_refl _
  exact Nat.le_of_lt (stage e)

theorem betweenBA (c : Mark) (p : CTS.Program) (i : Nat) :
    idle p c (date p c.q i (shift c.live)+1) (date p c.q i (shift c.live+1)) := by
  intro t g z
  have y {d : Nat} (l : shift c.live≤d) (h : d≤shift c.live+1) : ¬hit p c.q t d := by
    rintro ⟨_,v⟩
    have e : d<8 := Nat.lt_of_le_of_lt h (plenty _)
    rcases Nat.lt_trichotomy (place p t) i with m|m|m
    · have := column (p:=p) (q:=c.q) (r:=shift c.live) e m
      omega
    · rw [m] at v
      rcases Nat.eq_or_lt_of_le l with rfl|u
      · omega
      rw [show d=shift c.live+1 by omega] at v
      omega
    have := column (p:=p) (q:=c.q) (r:=d) (plenty c.live) m
    omega
  exact ⟨y (Nat.le_refl _) (Nat.le_succ _),y (Nat.le_succ _) (Nat.le_refl _)⟩

theorem betweenAB (c : Mark) (p : CTS.Program) (i : Nat) :
    idle p c (date p c.q i (shift c.live+1)+1) (date p c.q (i+1) (shift c.live)) := by
  intro t g z
  have y {d : Nat} (l : shift c.live≤d) (h : d≤shift c.live+1) : ¬hit p c.q t d := by
    rintro ⟨_,v⟩
    rcases Nat.lt_trichotomy (place p t) i with m|m|m
    · have := column (p:=p) (q:=c.q) (r:=shift c.live+1) (Nat.lt_of_le_of_lt h (plenty _)) m
      omega
    · rw [m] at v
      have := stageLe (p:=p) (q:=c.q) (i:=i) h
      omega
    rcases Nat.eq_or_lt_of_le (show i+1≤place p t from m) with u|u
    · rw [←u] at v
      have := stageLe (p:=p) (q:=c.q) (i:=i+1) l
      omega
    have := column (p:=p) (q:=c.q) (r:=d) (Nat.lt_of_succ_lt (plenty c.live)) u
    omega
  exact ⟨y (Nat.le_refl _) (Nat.le_succ _),y (Nat.le_succ _) (Nat.le_refl _)⟩

theorem retained (l : i<Slots.span p q) (u : atB p f q i live)
    (e : pair p f q i live=(a,b)) :
    ready p f ⟨q,live,b⟩ (date p q i (shift live+1)) ∧ f (date p q i (shift live+1))=a := by
  have g : f (date p q i (shift live))=b := congrArg Prod.snd e
  have h := previous u (selected l (Nat.lt_of_succ_lt (plenty live)))
  rw [g] at h
  exact ⟨wait h (stage (Nat.lt_succ_self _)) (betweenBA ⟨q,live,b⟩ p i),congrArg Prod.fst e⟩

theorem move (l : i<Slots.span p q) (u : atB p f q i live)
    (e : pair p f q i live=(false,false)) : atB p f q (i+1) live := by
  obtain ⟨y,d⟩ := retained l u e
  have h := answered y (selected l (plenty live)) (by rw [d];simp)
  rw [d] at h
  exact wait h (column (plenty live) (Nat.lt_succ_self _)) (betweenAB ⟨q,live,false⟩ p i)

theorem meet (h : q+(Queue.body w+1)=scale k v) (u : start p (trace p w) q live) :
    let x := TrackPairRead.code v.head?
    ∃i,i<Slots.span p q ∧ ready p (trace p w) ⟨q,live,x.2⟩ (date p q i (shift live+1)) ∧
      trace p w (date p q i (shift live+1))=x.1 := by
  obtain ⟨i,l,e,r⟩ := first p h live
  have a (j : Nat) (d : j≤i) : atB p (trace p w) q j live := by
    induction j with
    | zero => exact u
    | succ j ih => exact move (Nat.lt_trans d l) (ih (by omega)) (r j d)
  exact ⟨i,l,retained l (a i (Nat.le_refl _)) e⟩

end Rule30.TrackLyric.West.Rapid
