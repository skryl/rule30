import Rule30.WatchHeadCanalDyad

/-! One pair consists of a bit and its complement. The appendants
01 and 10 remove one pair and regenerate its complement at the rear.
The source proof permits arbitrary finite lists of independent bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus)

def program : CTS.Program :=
  ⟨2,by decide,fun i => if i.val=0 then [false,true] else [true,false]⟩

def tape : Word → Word
  | [] => []
  | b::w => b::(!b)::tape w
def turn : Word → Word
  | [] => []
  | b::w => w++[!b]
def rotate (w : Word) : Nat → Word
  | 0 => w
  | k+1 => turn (rotate w k)

def init (w : Word) := CTS.initial program (tape w)
def current (w : Word) (k : Nat) := Flare.Focus.Path.state program (tape w) k

theorem join (u v : Word) : tape (u++v)=tape u++tape v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [tape,ih]

theorem pair (w : Word) : iterateSource CTS.next (init w) 2=init (turn w) := by
  cases w with
  | nil => rfl
  | cons b w =>
    rw [turn,init,init,join]
    cases b <;> simp [tape,iterateSource,CTS.initial,CTS.next,program]

theorem phase (w : Word) (k : Nat) : current w (2*k)=init (rotate w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,current,Flare.Focus.Path.state,plus]
    change iterateSource CTS.next (current w (2*k)) 2=_
    rw [ih,pair];rfl

theorem size (w : Word) (k : Nat) : (rotate w k).length=w.length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rotate,←ih]
    cases rotate w k <;> simp [turn]

theorem transfer (u v : Word) :
    iterateSource CTS.next (init (u++v)) (2*u.length)=init (v++u.map Bool.not) := by
  induction u generalizing v with
  | nil => simp [iterateSource]
  | cons b u ih =>
    rw [List.cons_append,List.length_cons,show 2*(u.length+1)=2+2*u.length by omega,
      plus _ 2,pair,turn,List.append_assoc,ih,List.append_assoc]
    rfl

theorem invert (w : Word) :
    current w (2*w.length)=init (w.map Bool.not) := by
  simpa only [List.append_nil,List.nil_append] using transfer w []

theorem restore (w : Word) : current w (4*w.length)=init w := by
  rw [show 4*w.length=2*w.length+2*w.length by omega,current,Flare.Focus.Path.state,plus]
  change iterateSource CTS.next (current w (2*w.length)) (2*w.length)=_
  rw [invert,←List.length_map (f:=Bool.not)]
  change current (w.map Bool.not) _=_
  rw [invert]
  simp [List.map_map,Function.comp_def]

theorem active {w : Word} (g : w≠[]) (k : Nat) :
    Flare.Focus.Path.live program (tape w) k := by
  intro i _
  obtain ⟨j,l⟩ : ∃j,i=2*j ∨ i=2*j+1 := ⟨i/2,by omega⟩
  obtain ⟨a,v,e⟩ : ∃a v,rotate w j=a::v := by
    have h := size w j
    cases q : rotate w j with
    | nil => rw [q,List.length_nil] at h;exact False.elim (g (List.length_eq_zero_iff.mp h.symm))
    | cons a v => exact ⟨a,v,rfl⟩
  change ¬CTS.halted (current w i)
  rcases l with rfl|rfl
  · rw [phase,e]
    exact List.cons_ne_nil _ _
  have f : current w (2*j+1)=CTS.next (current w (2*j)) :=
    Flare.Focus.Path.successor ..
  rw [f,phase,e]
  cases a <;> exact List.cons_ne_nil _ _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dyad
