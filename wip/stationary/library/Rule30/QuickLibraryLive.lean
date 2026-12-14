import Rule30.QuickLibraryRun

/-!
The truth-table result is a real input to the next program. In
particular the next command can report it exactly once, or use it
as the initial state of the absorbing alarm with fresh data.
-/
namespace Rule30.Quick.Seven.Library
open Decade (Rail)
open Mixer (Wired Execution Tape watch mark epoch value)

def lead (n : Nat) := 114+8*n

theorem liveAt (n : Nat) : lead n+30=time n := by unfold lead time;omega

variable {z : Row} {n : Nat} {f : Fin 16} {a b : Bool}

theorem Result.startup {r : Rail} (h : Result z n f a b r) :
    Quiet (run z (lead n)) 30 ∧ value (run z (lead n)) 0=logic f a b ∧
      Mixer.Ready r (run (run z (lead n)) 30) := by
  change Quiet _ 30 ∧ run (run z (lead n)) 30 7=_ ∧ _
  rw [←run_add,liveAt]
  refine ⟨?_,h.out,h.live⟩
  intro t l
  rw [←run_add]
  exact h.silent _ (by have := liveAt n;omega)

private theorem awake {r : Nat → Rail} {p : Tape} {u : Row}
    (w : Wired p r) (s : Mixer.Ready (r 0) (run u 30)) :
    ∀ k, Mixer.Tick (p k) (run u (epoch k)) := by
  have y (k : Nat) : Mixer.Ready (r k) (run u (epoch k)) := by
    induction k with
    | zero => exact s
    | succ k ih =>
      rw [w] at ih
      rw [Mixer.successor,run_add]
      exact (Mixer.instruction (o:=p k) ih).2
  intro k
  have t := y k
  rw [w] at t
  exact (Mixer.instruction (o:=p k) t).1

def Online (p : Tape) (z : Row) (n : Nat) :=
  ∀ k, Mixer.Tick (p k) (run z (time n+54*k))

theorem Result.online {r : Nat → Rail} {p : Tape} (h : Result z n f a b (r 0)) (w : Wired p r) :
    Online p z n := by
  intro k
  have y := awake w h.startup.2.2 k
  rw [←run_add,epoch,←Nat.add_assoc,liveAt] at y
  exact y

theorem Result.once (h : Result z n f a b (Mixer.tape [.emit])) (t : Nat) :
    (Mixer.mark false).fires (run z t) ↔ t=161+8*n ∧ logic f a b=false := by
  obtain ⟨u,v⟩ := Mixer.instruction (o:=.emit) (r:=Mixer.tape []) h.live
  by_cases l : t<time n
  · simp only [iff_false_left (h.silent t l)]
    unfold time at l
    omega
  rw [show t=time n+(t-time n) by omega,run_add]
  by_cases e : t-time n<54
  · rw [u.outputs _ _ e,h.out]
    simp only [Mixer.delay,Bool.false_eq_true,↓reduceIte]
    unfold time at *
    constructor
    · rintro ⟨_,q,k⟩;exact ⟨by omega,q⟩
    · rintro ⟨k,q⟩;exact ⟨rfl,q,by omega⟩
  have y := Mixer.stopped v false (t-time n-54)
  rw [←run_add,show 54+(t-time n-54)=t-time n by omega] at y
  rw [iff_false_left y]
  unfold time at *
  omega

def sample (z : Row) (n k : Nat) := run z (163+8*n+108*k) 10
def triggered (z : Row) (n k : Nat) (bit : Bool) := bit=true ∨ ∃ i, i≤k ∧ sample z n i=true

theorem Result.alarm {r : Nat → Rail} (h : Result z n f a b (r 0)) (w : Wired watch r) (t : Nat) :
    (Mixer.mark false).fires (run z t) ↔
      ∃ k, t=215+8*n+108*k ∧ triggered z n k (logic f a b) := by
  let u := run z (lead n)
  have go := awake w h.startup.2.2
  have eq (k : Nat) : Mixer.flag u (k+1)=(Mixer.flag u k || Mixer.input u k) := by
    have step (j : Nat) : value u (j+1)=(watch j).update (value u j) (Mixer.fresh u j) := by
      rw [value,Mixer.successor,run_add,value,Mixer.fresh,run_add u _ 19]
      exact (go j).update
    rw [Mixer.flag_eq,Mixer.flag_eq,Mixer.input_eq,show 2*(k+1)=2*k+1+1 by omega,
      step,Mixer.odd,step,Mixer.even]
    simp [Mixer.Op.update,Sampler.nor]
  have init : Mixer.flag u 0=logic f a b := h.startup.2.1
  have s (i : Nat) : Mixer.input u i=sample z n i := by
    rw [Mixer.input,show u=run z (lead n) by rfl,←run_add,sample,
      show lead n+(49+108*i)=163+8*n+108*i by unfold lead;omega]
  have seen (k : Nat) : Mixer.flag u (k+1)=true ↔ triggered z n k (logic f a b) := by
    induction k with
    | zero => simp [eq,init,s,triggered]
    | succ k ih =>
      rw [eq,Bool.or_eq_true,ih,s,triggered,triggered]
      constructor
      · rintro ((a|⟨j,l,b⟩)|b)
        · exact Or.inl a
        · exact Or.inr ⟨j,by omega,b⟩
        · exact Or.inr ⟨k+1,by omega,b⟩
      rintro (a|⟨j,l,b⟩)
      · exact Or.inl (Or.inl a)
      by_cases e : j=k+1
      · exact Or.inr (e ▸ b)
      exact Or.inl (Or.inr ⟨j,by omega,b⟩)
  have atTick (i d : Nat) (l : d<54) : (Mixer.mark false).fires (run z (time n+54*i+d)) ↔
      watch i=.emit ∧ value u i=false ∧ d=17 := by
    rw [←liveAt, Nat.add_assoc,run_add _ _ d,run_add z (lead n)]
    exact (go i).outputs false d l
  have latest (k : Nat) : value u (2*k+1)=false ↔ triggered z n k (logic f a b) := by
    rw [←seen,Mixer.flag_eq,show 2*(k+1)=2*k+1+1 by omega,value u (_+1+1),
      Mixer.successor,run_add]
    rw [(go (2*k+1)).update,Mixer.odd]
    simp [Mixer.Op.update,value]
  constructor
  · intro y
    have l : time n≤t := Nat.le_of_not_lt (fun a => h.silent _ a y)
    let i := (t-time n)/54
    let d := (t-time n)%54
    have p : t=time n+54*i+d := by unfold i d;omega
    rw [p] at y
    obtain ⟨v,b,e⟩ := (atTick i d (by unfold d;omega)).mp y
    have q : i%2≠0 := by intro a;simp [watch,a] at v
    obtain ⟨k,f⟩ : ∃ k, i=2*k+1 := ⟨i/2,by omega⟩
    rw [f] at b
    exact ⟨k,by unfold time at p;omega,(latest k).mp b⟩
  rintro ⟨k,rfl,y⟩
  rw [show 215+8*n+108*k=time n+54*(2*k+1)+17 by unfold time;omega]
  exact (atTick _ _ (by decide)).mpr ⟨Mixer.odd k,(latest k).mpr y,rfl⟩

end Rule30.Quick.Seven.Library
