import Rule30.TrackSpoolSwitchBoard

/-! The same ten-site panels supply two kinds of physical
observations. At T−12 they distinguish three possible outputs
of a substitution followed by another turn. At T−11 a single
Rule 30 update supplies both literal values without any parity
input to the reader. -/
namespace Rule30.TrackSpool.Switch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1600000

def probe (y : Row) (s : Nat) (z : Int) (r i k : Nat) :=
  y (Cross.tag z r i k+↑s)
def pin (y : Row) (s : Nat) (z : Int) (r j i : Nat) (a : Bool) :=
  probe y s (atLane z r j) r i (if a then 1 else 6)
def constant (y : Row) (s : Nat) (z : Int) (j : Nat) (a : Bool) :=
  y (z+↑(s+1:Nat)+(if a then 3 else 4)+5*↑j)

variable {x : Row} {z : Int} {r j k i h t s e : Nat} {p b : Bool} {bs w v : Word}

theorem panel (g : Cross.Live x s z p r (b::bs)) (l : i<r) (a : k<10) :
    probe (run x s) s z r i k=(Cross.display p b)[k]?.getD false := by
  rw [Cross.panel g l k a];rfl

theorem tick (g : Cross.Live x s z p r (b::bs)) (l : i<r) (a : k+2<10) :
    probe (run x (s+1)) s z r i (k+1)=
      localRule ((Cross.display p b)[k+2]?.getD false) ((Cross.display p b)[k+1]?.getD false)
        ((Cross.display p b)[k]?.getD false) := by
  rw [←panel g l a,←panel g l (show k+1<10 by omega),←panel g l (show k<10 by omega)]
  unfold probe
  rw [run,step]
  congr 2 <;> unfold Cross.tag <;> omega

theorem direct (g : Cross.Live x s z p r (b::bs)) (l : i<r) :
    probe (run x (s+1)) s z r i 1=b ∧ probe (run x (s+1)) s z r i 6=(!b) := by
  rw [tick (k:=0) g l (by decide),tick (k:=5) g l (by decide)]
  cases p <;> cases b <;> decide

theorem along (g : Cross.Live x s z p r bs) (a : bs[j]?=some b) (l : i<r) (q : Bool) :
    pin (run x (s+1)) s z r j i q=decide (b=q) := by
  induction bs generalizing z p j with
  | nil => contradiction
  | cons c bs ih =>
    cases j
    · have e : c=b := by simpa using a
      subst c
      have f := direct g l
      rw [pin,atLane,Nat.mul_zero,Int.natCast_zero,Int.sub_zero]
      cases q
      · rw [if_neg Bool.false_ne_true,f.2];cases b <;> rfl
      rw [if_pos rfl,f.1];cases b <;> rfl
    rw [pin,down]
    exact ih (Cross.pass g).1 a

theorem stable (g : Front.East x z) (e j : Nat) (a : Bool) :
    constant (run x (Cross.time e+1)) (Cross.time e) z j a=a := by
  have h := Cross.later e
  rw [constant,Window.downstream g _ _ (by split <;> omega),Pulse.travel,Pulse.base]
  cases a
  · rw [decide_eq_false (by simp;omega)]
  rw [decide_eq_true (by simp;omega)]

theorem crop (g : Cross.Live x s z p r (bs++w)) : Cross.Live x s z p r bs := by
  have h := g.2
  rw [Cross.ribbon,List.flatMap_append,List.length_append,Cross.collect] at h
  exact ⟨g.1,(List.append_inj h (Cross.length _ _ _ _)).1⟩

theorem beginAt (g : Cross.Live x s z true r (laneBits h t w)) :
    Cross.Live x s (Cross.lower z r) (phase t) r (select h t w) := by
  have a := (Cross.pass g).1
  have f : Cross.next true (phase t)=phase t := by cases phase t <;> rfl
  rw [f] at a
  exact crop a

def cursor (y : Row) (s : Nat) (z : Int) (r t : Nat) :=
  y (Cross.tap z r (count t+1)+↑s)

theorem endAt (g : Cross.Live x s z true r (laneBits h t w)) :
    cursor (run x s) s z r t=finish (phase t) (select h t w) := by
  have a : Cross.Live x s z true r (phase t::select h t w) :=
    crop (w:=reserve h t w) g
  have f := Cross.last a (by simp) 0
  have u : Cross.next true (phase t)=phase t := by cases phase t <;> rfl
  rw [List.length_cons,select,List.length_ofFn,computed,finish,u] at f
  exact f

/-- Ray carrying the lone high of a generated zero record. -/
def ray (z : Int) (r j : Nat) := Cross.start (atLane z r j) r-2
def control (y : Row) (s : Nat) (z : Int) (r j : Nat) := y (ray z r j+↑(s+1:Nat))

theorem onRay (g : Cross.Live x s z p r (b::bs)) :
    run x (s+1) (Cross.start z r-2+↑(s+1:Nat))=(!b) := by
  have e : Cross.raw x s (Cross.start z r-1)=p := by
    have h := Cross.look x s (Cross.start z r) 35 1 (by decide)
    rw [(Cross.parts g).1] at h
    have f : (Cross.localWord p b)[1]?=some p := by cases p <;> cases b <;> decide +kernel
    rw [f] at h
    exact (Option.some.inj h).symm
  have a := Cross.wires g
  rw [run,step,show Cross.start z r-2+↑(s+1:Nat)-1=Cross.start z r-2+↑s by omega,
    show Cross.start z r-2+↑(s+1:Nat)+1=Cross.start z r+↑s by omega,
    show Cross.start z r-2+↑(s+1:Nat)=Cross.start z r-1+↑s by omega]
  change localRule (Cross.raw x s _) (Cross.raw x s _) (Cross.raw x s _)=_
  rw [a.2,e,a.1]
  cases p <;> cases b <;> rfl

theorem lowPin (g : Cross.Live x s z p r bs) (a : bs[j]?=some b) :
    control (run x (s+1)) s z r j=(!b) := by
  induction bs generalizing z p j with
  | nil => contradiction
  | cons c bs ih =>
    cases j
    · have f : c=b := by simpa using a
      subst c
      rw [control,ray,atLane,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,onRay g]
    rw [control,ray,down]
    exact ih (Cross.pass g).1 a

theorem mark (g : Cross.Live x s z p r bs) (a : bs[j]?=some b) (l : i<r) (q : Bool) :
    (if q then pin (run x (s+1)) s z r j i true else control (run x (s+1)) s z r j)=
      decide (b=q) := by
  rw [along g a l,lowPin g a]
  cases q <;> cases b <;> rfl

end Rule30.TrackSpool.Switch
