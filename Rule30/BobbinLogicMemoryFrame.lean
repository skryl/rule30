import Rule30.BobbinLogicMemoryResult

/-! Exact control from between two known, arbitrary flanks. First
erase the prefix by choosing its entering history, inverting the
suffix action as necessary. Then extend the history to erase that
suffix too. Any longer delay and either target are possible. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Memory
open Action (act below inv)
open Drift (Sends)
set_option Elab.async false

def Clear (p : Digit) (a b s : Tape) :=
  below a (p::act b s)=[] ∧ below b s=[]

variable {p : Digit} {a b s : Tape} {n : Nat}

theorem clear (p : Digit) (a b : Tape) : ∃s,Clear p a b s := by
  obtain ⟨t,_,e⟩ := Recover.erase p a
  let g := act (inv t.length b) t
  have f : act b g=t := by
    have r := (Action.inverse b t _ rfl).2
    rw [Action.append] at r
    exact r
  obtain ⟨u,h⟩ := Energy.joint [below b g]
  refine ⟨g++u,?_,?_⟩
  · rw [Action.extend,f,←List.cons_append,Action.below.append]
    have j : below a (p::t)=[] := e
    rw [j];exact (Sends.empty _).2
  rw [Action.below.append]
  exact h _ List.mem_cons_self

theorem Clear.extend (h : Clear p a b s) (v : Tape) : Clear p a b (s++v) := by
  constructor
  · rw [Action.extend,←List.cons_append,Action.below.append,h.1]
    exact (Sends.empty _).2
  rw [Action.below.append,h.2]
  exact (Sends.empty _).2

def fill (p : Digit) (a b s : Tape) (x : State) :=
  Recover.code (act a (p::act b s)) (s++[x.write]) x.ones

theorem Clear.fill (h : Clear p a b s) (x : State) :
    turns ⟨p,a++Memory.fill p a b s x++b⟩ (s.length+1)=x := by
  let t := p::act b s
  have l : t.length=s.length+1 := by rw [show t=p::act b s by rfl,List.length_cons,Action.length]
  have k : Sends t a (act a t) [] := ⟨rfl,h.1⟩
  have g : Sends (act a t) (Memory.fill p a b s x) (s++[x.write]) x.ones :=
    Recover.realizes _ _ _ (by rw [Action.length,l,List.length_append];rfl)
  have z : Sends (s++[x.write]) b (act b s++[x.write]) [] :=
    (show Sends s b (act b s) [] from ⟨rfl,h.2⟩).thenRun (Sends.empty _)
  have d := (k.join g).join z
  have c := Scale.closes (p:=p) (i:=t) (q:=x.write)
    (a:=a++Memory.fill p a b s x++b) (by rw [d.1];rfl)
  rw [l,d.2,List.nil_append,List.append_nil] at c
  exact c

theorem frame (p : Digit) (a b : Tape) :
    ∃k,∀n,k≤n → ∀x : State,∃v,turns ⟨p,a++v++b⟩ n=x := by
  obtain ⟨s,h⟩ := clear p a b
  refine ⟨s.length+1,?_⟩
  intro n l x
  have c := (h.extend (List.replicate (n-(s.length+1)) 0)).fill x
  rw [List.length_append,List.length_replicate] at c
  rw [show s.length+(n-(s.length+1))+1=n by omega] at c
  exact ⟨_,c⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Memory
