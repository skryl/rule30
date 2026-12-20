import Rule30.BobbinLogicReturnCallsBase25Binary
import Rule30.BobbinLogicTailResult

/-! A cyclic tag step uses one scanning state per program position.
An echo pass restores the order of the pending queue without advancing
the program. The reduction is conditional on the controller table. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch.Tag
open HiddenTile.Ivy.Fifo (Word cursor takeOne line table)
open Tail (rule Normal)
set_option Elab.async false
set_option maxRecDepth 20000

abbrev PC (p : CTS.Program) := Bool × Fin p.size

def machine (p : CTS.Program) : Machine (PC p) where
  emit s b := if s.1 then [b] else rule (p.rules s.2) b
  step s _ := if s.1 then s else (false,Tail.advance p s.2)
  flip s := (!s.1,s.2)

def states (p : CTS.Program) : List (PC p) :=
  (List.ofFn fun i : Fin p.size => (false,i)) ++
  (List.ofFn fun i : Fin p.size => (true,i))

theorem all (p : CTS.Program) (i : PC p) : i∈states p := by
  obtain ⟨_|_,a⟩ := i <;> simp [states,List.mem_ofFn]

variable (p : CTS.Program)

def active (i : Fin p.size) (x y : Word) : Row (PC p) := ⟨(false,i),x,y⟩
def moving (i : Fin p.size) (x y : Word) : Row (PC p) := ⟨(true,i),x,y⟩
def initial (w : Word) := active p (cursor p 0) w []

theorem echo (i : Fin p.size) (x y : Word) :
    runAt (machine p) (moving p i x y) x.length=moving p i [] (y++x) := by
  induction x generalizing y with
  | nil => rw [List.append_nil];rfl
  | cons b x ih =>
    rw [List.length_cons,Nat.add_comm,combine]
    change runAt (machine p) (moving p i x (y++[b])) x.length=_
    rw [ih,List.append_assoc]
    rfl

theorem turnAround (i : Fin p.size) (y : Word) (h : y≠[]) :
    runAt (machine p) (active p i [] y) (1+y.length+1)=active p i y [] := by
  have a : runAt (machine p) (active p i [] y) 1=moving p i y.reverse [] := by
    cases y
    · contradiction
    rfl
  have b := echo p i y.reverse []
  rw [List.length_reverse,List.nil_append] at b
  rw [runAt,combine,a,b]
  have r : ∀z : Word,z≠[] →
      next (machine p) (moving p i [] z)=active p i z.reverse [] := by
    rintro (_|⟨b,z⟩) j
    · contradiction
    rfl
  rw [r _ (by simpa),List.reverse_reverse]

theorem settle (i : Fin p.size) (x y : Word) :
    ∃n u v,Normal u v ∧ x++y=u++v ∧
      runAt (machine p) (active p i x y) n=active p i u v := by
  cases x with
  | cons b x => exact ⟨0,b::x,y,by simp [Normal],rfl,rfl⟩
  | nil =>
    by_cases h : y=[]
    · subst y
      exact ⟨0,[],[],by simp [Normal],rfl,rfl⟩
    exact ⟨_,y,[],by simp [Normal],by simp,turnAround p i y h⟩

theorem stages (w : Word) (t : Nat) :
    ∃n i x y,t≤n ∧ Normal x y ∧ line p w t=x++y ∧
      (x≠[] → i=cursor p t) ∧ runAt (machine p) (initial p w) n=active p i x y := by
  induction t with
  | zero => exact ⟨0,cursor p 0,w,[],Nat.zero_le _,by simp [Normal],by rw [List.append_nil];rfl,fun _ => rfl,rfl⟩
  | succ t ih =>
    obtain ⟨n,j,x,y,g,a,b,l,c⟩ := ih
    rw [HiddenTile.Ivy.Fifo.tick,b]
    cases x with
    | nil =>
      rw [a rfl] at c ⊢
      -- An empty configuration is fixed, including its saved phase.
      refine ⟨n+1,j,[],[],by omega,by simp [Normal],rfl,by simp,?_⟩
      rw [runAt,c]
      rfl
    | cons bit x =>
      rw [l (by simp)] at c
      let i := cursor p t
      let r := rule (p.rules i)
      let y' := y++r bit
      obtain ⟨k,u,v,a',e,f⟩ := settle p (Tail.advance p i) x y'
      refine ⟨n+1+k,cursor p (t+1),u,v,by omega,a',?_,fun _ => rfl,?_⟩
      · rw [←e,List.cons_append,takeOne]
        cases bit <;> simp [y',r,rule,table,i]
      rw [combine,runAt,c,←Tail.next]
      exact f

theorem persist {r : Row (PC p)} (h : done r) (n : Nat) :
    runAt (machine p) r n=r := by
  obtain ⟨i,x,y⟩ := r
  obtain ⟨a,b⟩ := h
  change x=[] at a
  change y=[] at b
  subst x;subst y
  induction n with
  | zero => rfl
  | succ n ih => rw [runAt,ih];rfl

theorem halts (w : Word) :
    (∃t,done (runAt (machine p) (initial p w) t)) ↔ ∃t,line p w t=[] := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,i,x,y,a,_,b,_,c⟩ := stages p w t
    have e := combine (machine p) (initial p w) t (n-t)
    rw [Nat.add_sub_of_le a,persist p h,c] at e
    rw [←e] at h
    have z : x=[] ∧ y=[] := h
    exact ⟨t,by rw [b,z.1,z.2];rfl⟩
  rintro ⟨t,h⟩
  obtain ⟨n,i,x,y,_,_,b,_,c⟩ := stages p w t
  rw [h,eq_comm,List.append_eq_nil_iff] at b
  exact ⟨n,by rw [c];exact b⟩

theorem verified (D : Table (PC p)) (ok : check (machine p) D (states p)=true) (w : Word) :
    (∃t,line Bobbin.source (tape D (initial p w)) t=[]) ↔ ∃t,line p w t=[] :=
  (Switch.verified (machine p) D (all p) ok (initial p w)).trans (halts p w)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Base25.Switch.Tag
