import Rule30.CopperGuardBank

/-!
Execution of a contiguous interval of cyclic tag instructions.
The first scan writes exactly the selected appendant. The second
produces a new packet, whose first bit is again the selected bit.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Siren (after add)

def cfg (t : Word) (k : Nat) (w : Word) : CTS.Config (program t) :=
  ⟨⟨k%(program t).size,Nat.mod_lt _ (program t).positive⟩,w⟩

def products : List Word → Word → Word
  | r::rs, b::w => (if b then r else [])++products rs w
  | _, _ => []

def Slice (t : Word) (k : Nat) (r : List Word) :=
  ∃ u v : List Word, u.length=k ∧ rules t=u++r++v

variable {t r w : Word} {k : Nat} {rs : List Word}

theorem Slice.head (h : Slice t k (r::rs)) :
    (program t).rules (cfg t k w).phase=r := by
  obtain ⟨u,v,e,a⟩ := h
  have z : k<(rules t).length := by rw [a];simp;omega
  have g : (rules t)[k]?=some r := by
    rw [a,List.append_assoc,List.getElem?_append_right (by omega),
      show k-u.length=0 by omega]
    rfl
  rw [List.getElem?_eq_getElem z] at g
  apply Eq.trans _ (Option.some.inj g)
  change (rules t)[k%(rules t).length]'(Nat.mod_lt _ (program t).positive)=_
  simp only [Nat.mod_eq_of_lt z]

theorem Slice.tail (h : Slice t k (r::rs)) : Slice t (k+1) rs := by
  obtain ⟨u,v,e,a⟩ := h
  refine ⟨u++[r],v,by simp [e],?_⟩
  simp [a]

theorem Slice.step (h : Slice t k (r::rs)) (b : Bool) (v : Word) :
    CTS.next (cfg t k (b::v))=cfg t (k+1) (v++if b then r else []) := by
  have e := h.head (w:=b::v)
  change (program t).rules ⟨k%(program t).size,_⟩=r at e
  cases b <;> simp [cfg,CTS.next,e]

theorem scan (h : Slice t k rs) (e : rs.length=w.length) (v : Word) :
    after (cfg t k (w++v)) w.length=cfg t (k+w.length) (v++products rs w) := by
  induction w generalizing rs k v with
  | nil =>
    have z : rs=[] := List.length_eq_zero_iff.mp e
    rw [z,List.nil_append,List.length_nil,show products [] []=[] from rfl,List.append_nil]
    rfl
  | cons b w ih =>
    cases rs with
    | nil => simp at e
    | cons r rs =>
      simp only [List.length_cons,Nat.succ.injEq] at e
      rw [List.cons_append,List.length_cons,Nat.add_comm _ 1,add]
      change after (CTS.next (cfg t k (b::(w++v)))) w.length=_
      rw [h.step,List.append_assoc,ih h.tail e,products,List.append_assoc,
        show k+1+w.length=k+(1+w.length) by omega]

def pre : Word → Word → List Word
  | [], _ => []
  | b::x,y => output b (x++y)::[]::[true]::[]::[false]::pre x y

theorem split (x y : Word) :
    stages (x++y)=pre x y++stages y ∧ (pre x y).length=finish x ∧
    products (pre x y) (code x)=[] := by
  induction x with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons b x ih =>
    obtain ⟨s,l,p⟩ := ih
    rw [List.cons_append,stages,s,pre]
    cases b <;> simp [l,products,p,code,finish,Nat.mul_succ]

theorem writes (x y : Word) (b : Bool) :
    products (pre x (b::y)++[output b y]) (input x)=output b y := by
  induction x with
  | nil => simp [pre,input,code,products]
  | cons c x ih =>
    unfold input at *
    cases c <;> simp [pre,code,products,ih]

theorem invert (t : Word) : products (stages t) (inverse t)=extra t := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp [stages,inverse,extra,products,ih]

def post (y : Word) : List Word := []::[true]::[]::[false]::stages y

theorem again (b : Bool) (y : Word) : products (post y) (output b y)=packet b y := by
  cases b <;> simp [packet,output,post,products,invert]

end Rule30.Copper.GuardBank
