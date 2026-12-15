import Rule30.QuickStopChimeAbsent

/-! Supply an arbitrary stream of ordinary writes. A nonempty
payload starts with a blank triple. Each free symbol occupies
one more triple x00. All ordinary ones are aligned to phase two.
The 11 marker is absent before an actual phase-one append. -/
namespace Rule30.Quick.Stop.Free.Port.Chime.Stream
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open CTS (Config halted)

structure Tape where
  b : Bool
  u : Word
deriving DecidableEq

def pad : Word → Word
  | [] => []
  | x::u => x::false::false::pad u

def unpad : Word → Word
  | x::_::_::u => x::unpad u
  | _ => []

def guard : Word → Word
  | [] => []
  | x::u => false::x::u

def tail (s : Tape) := pad (guard s.u)
def tape (s : Tape) := false::s.b::tail s
def take : Word → Tape
  | _::b::u => ⟨b,(unpad u).drop 1⟩
  | _ => ⟨false,[]⟩
def current (s : Tape) := Flare.Focus.Path.state program (tape s)
def time (s : Tape) (i : Nat) := 2*Binary.elapsed program (tape s) i
def busy (s : Tape) := s.b=false ∧ true∈s.u
def Good (c : Config program) :=
  ∃ u : Word,c=⟨⟨0,by decide⟩,false::false::pad u⟩ ∨
    c=⟨⟨1,by decide⟩,false::pad u⟩ ∨ c=⟨⟨2,by decide⟩,pad u⟩
def marker (w : Word) := ∃ u v : Word,w=u++true::true::v

theorem left (u : Word) : unpad (pad u)=u := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [pad,unpad,ih]

theorem padded (u v : Word) : pad (u++v)=pad u++pad v := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [List.cons_append,pad,pad,ih];rfl

theorem length (u : Word) : (pad u).length=3*u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => simp only [pad,List.length_cons,ih];omega

theorem member (u : Word) : true∈pad u ↔ true∈u := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [pad,ih]

theorem back (s : Tape) : take (tape s)=s := by
  change Tape.mk s.b ((unpad (pad (guard s.u))).drop 1)=s
  rw [left]
  rcases s with ⟨b,_|⟨x,u⟩⟩ <;> rfl

private theorem noZero {u : Word} (h : ¬marker u) : ¬marker (false::u) := by
  rintro ⟨_|⟨x,v⟩,w,e⟩
  · simp at e
  exact h ⟨v,w,(List.cons.inj e).2⟩

private theorem noDigit (x : Bool) {u : Word} (h : ¬marker u) : ¬marker (x::false::u) := by
  rintro ⟨_|⟨y,v⟩,w,e⟩
  · simp at e
  exact noZero h ⟨v,w,(List.cons.inj e).2⟩

theorem noPair (u : Word) : ¬marker (pad u) := by
  induction u with
  | nil => simp [pad,marker]
  | cons x u ih => exact noDigit _ (noZero ih)

private theorem invariant {c : Config program} (h : Good c) :
    Good (CTS.next c) ∧ ¬target.marked c ∧ ¬marker c.tape ∧
    (true∈c.tape → true∈(CTS.next c).tape) := by
  obtain ⟨u,rfl|rfl|rfl⟩ := h
  · refine ⟨⟨u,.inr (.inl rfl)⟩,fun m => ?_,noZero (noZero (noPair u)),?_⟩
    · exact Bool.false_ne_true (Option.some.inj m.2)
    intro g
    exact (List.mem_cons.mp g).resolve_left (by decide : true≠false)
  · refine ⟨⟨u,.inr (.inr rfl)⟩,fun m => ?_,noZero (noPair u),?_⟩
    · exact Bool.false_ne_true (Option.some.inj m.2)
    intro g
    exact (List.mem_cons.mp g).resolve_left (by decide : true≠false)
  refine ⟨?_,fun m => ?_,noPair u,?_⟩
  · cases u with
    | nil => exact ⟨[],.inr (.inr rfl)⟩
    | cons x u =>
      cases x
      · exact ⟨u,.inl (by simp [CTS.next,program,pad])⟩
      refine ⟨u++[true],.inl ?_⟩
      rw [padded];simp [CTS.next,program,pad]
  · exact (by decide : (2:Nat)≠1) (congrArg Fin.val m.1)
  cases u with
  | nil => exact id
  | cons x u =>
    cases x
    · intro g
      exact (List.mem_cons.mp g).resolve_left (by decide : true≠false)
    intro _
    exact List.mem_append_right (false::false::pad u) (show true∈[true,false,false] by decide)

variable (s : Tape)

theorem remains (h : s.b=false) (i : Nat) :
    Good (current s i) ∧ (true∈s.u → true∈(current s i).tape) := by
  induction i with
  | zero =>
    change Good (CTS.initial program (tape s)) ∧ (true∈s.u → true∈tape s)
    rw [tape,h]
    refine ⟨⟨guard s.u,.inl rfl⟩,?_⟩
    intro g
    have q : true∈guard s.u := by cases e : s.u <;> rw [e] at g <;> simp_all [guard]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((member _).mpr q))
  | succ i ih =>
    rw [current,Flare.Focus.Path.successor]
    have a := invariant ih.1
    exact ⟨a.1,fun g => a.2.2.2 (ih.2 g)⟩

theorem silent (h : s.b=false) (i : Nat) :
    ¬target.marked (current s i) ∧ ¬marker (current s i).tape := by
  have g := invariant (remains s h i).1
  exact ⟨g.2.1,g.2.2.1⟩

theorem running (h : busy s) (i : Nat) : ¬halted (current s i) := by
  intro g
  have v := (remains s h.1 i).2 h.2
  rw [show (current s i).tape=[] from g] at v
  contradiction

theorem more (h : busy s) (n : Nat) :
    ∃ i,n≤i ∧ ∃ w,(current s i).phase.val=2 ∧ (current s i).tape=true::w ∧
      (current s (i+1)).tape=w++[true,false,false] := by
  have y := running s h
  suffices ∀ m i,(current s i).tape.length<m →
      ∃ j,i≤j ∧ ∃ w,(current s j).phase.val=2 ∧ (current s j).tape=true::w ∧
      (current s (j+1)).tape=w++[true,false,false] by
    exact this (_+1) n (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro i hi;omega
  | succ m ih =>
    intro i hi
    cases a : (current s i).tape with
    | nil => exact False.elim (y i a)
    | cons x u =>
      cases x
      · have v : (current s (i+1)).tape=u := by
          rw [current,Flare.Focus.Path.successor,←current,CTS.next,a];rfl
        rw [a,List.length_cons] at hi
        obtain ⟨j,l,z⟩ := ih (i+1) (by rw [v];omega)
        exact ⟨j,by omega,z⟩
      have p : (current s i).phase.val=2 := by
        obtain ⟨v,z|z|z⟩ := (remains s h.1 i).1
        · rw [z] at a;simp at a
        · rw [z] at a;simp at a
        rw [z]
      refine ⟨i,Nat.le_refl _,u,p,a,?_⟩
      rw [current,Flare.Focus.Path.successor,←current,CTS.next,a]
      simp [program,p]

theorem beginning :
    (current s 0).tape=tape s ∧ (current s 1).tape=s.b::tail s ∧
    (current s 2).tape=tail s++(if s.b then [true,true] else []) :=
  ⟨rfl,rfl,by
    rcases s with ⟨_|_,u⟩
    · rw [if_neg (Bool.false_ne_true : (⟨false,u⟩ : Tape).b≠true),List.append_nil];rfl
    rfl⟩

theorem reserved :
    ¬marker (current s 0).tape ∧ ¬marker (current s 1).tape ∧
    (marker (current s 2).tape ↔ s.b=true) ∧
    ((∃ i,marker (current s i).tape) ↔ s.b=true) := by
  have y : ¬marker (s.b::tail s) := by
    unfold tail
    cases s.u with
    | nil =>
      rintro ⟨v,w,e⟩
      have a := congrArg List.length e
      simp [guard,pad] at a
      omega
    | cons x u => exact noDigit _ (noZero (noZero (noPair (x::u))))
  have f : marker (current s 2).tape ↔ s.b=true := by
    cases e : s.b
    · exact iff_of_false (silent s e 2).2 (by decide)
    rw [(beginning s).2.2,e,if_pos rfl]
    exact iff_of_true ⟨tail s,[],rfl⟩ rfl
  refine ⟨noZero y,y,f,?_,fun e => ⟨2,f.mpr e⟩⟩
  rintro ⟨i,g⟩
  cases e : s.b
  · exact False.elim ((silent s e i).2 g)
  rfl

end Rule30.Quick.Stop.Free.Port.Chime.Stream
