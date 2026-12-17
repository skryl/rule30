import Rule30.BobbinLogicEnergyReset
import Rule30.BobbinLogicBranchNode

/-! Adjust a single requested increment at any depth. Earlier actions
on every history are preserved. Later siblings need not be preserved. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Branch (Same Match sec jump weight)
open Action (act below)
set_option Elab.async false

def adjust (i d j : Digit) : Digit := if i=j then d else if i+1=j then 0-d else 0

theorem zeroTotal (i d : Digit) : Branch.sum (adjust i d)=0 := by
  decide +revert +kernel

theorem quietJump {w : Tape} (q : Branch.Quiet w) : jump w=0 := by
  have e := q 0
  rw [Affine.endAt] at e
  exact (show ∀x : Digit,0+x=0 → x=0 by decide) _ e

theorem quietFirst {w : Tape} (q : Branch.Quiet w) : Same 1 w [] := by
  intro s l
  obtain ⟨t,i,rfl,r⟩ := Action.split (k:=0) l
  rw [List.eq_nil_of_length_eq_zero r,List.nil_append,act,q]
  rfl

theorem needle (p : Tape) (d : Digit) :
    ∃w, Same p.length w [] ∧ jump (below w p)=d ∧ (p≠[] → Match w []) := by
  induction p with
  | nil =>
    exact ⟨Branch.standard d 0,fun s l => by rw [List.eq_nil_of_length_eq_zero l];rfl,
       (Branch.standard.spec ..).1,fun e => False.elim (e rfl)⟩
  | cons i p ih =>
    obtain ⟨u,a,e,f⟩ := ih
    cases p with
    | nil =>
      let v := Branch.bank (adjust i d)
      have h : Branch.Quiet v := Branch.bank.quiet _
      have g : Branch.shifts (sec v)=adjust i d := Branch.bank.shifts _
      refine ⟨v,quietFirst h,?_,fun _ => ⟨quietJump h,?_⟩⟩
      · change Branch.shifts (sec v) i=d
        rw [g,adjust,if_pos rfl]
      rw [←Branch.total,g,zeroTotal];rfl
    | cons j p =>
      let s := j::p
      obtain ⟨w,q,z,b,c⟩ := Branch.matchLocal
        ((Branch.matchValid 0).sym (f (List.cons_ne_nil _ _))) (s.length+1) i
      rw [List.append_nil] at b
      refine ⟨w,?_,?_,fun _ => z _ (Branch.matchValid _) Branch.matchCommutes⟩
      · intro r l
        match r with
        | [] => contradiction
        | k::t =>
          have lt : t.length=s.length := Nat.succ.inj l
          rw [act,q]
          change k::act (sec w k) t=k::act [] t
          by_cases h : k=i
          · subst k
            rw [b.drop t lt,a t lt]
          rw [(c k h).drop t lt]
      exact (b.label s (Nat.lt_succ_self _)).trans e

theorem extendOne (v p : Tape) (x y : Digit) :
    ∃w, Same p.length w v ∧ act w (p++[x])=act v p++[y] := by
  obtain ⟨u,h,g,_⟩ := needle (act v p) (y-(x+jump (below v p)))
  rw [Action.length] at h
  refine ⟨v++u,?_,?_⟩
  · intro s l
    rw [Action.append,h _ ((Action.length ..).trans l),Action.none]
  rw [Action.last,Action.append,h _ (Action.length ..),Action.none,Action.shift,
    Action.below.product,Affine.endAt]
  change act v p++[x+(0+jump (below v p++below u (act v p)))]=_
  rw [Branch.joinJump,g]
  exact congrArg (fun i => act v p++[i])
    ((show ∀a b c : Digit,a+(0+(b+(c-(a+b))))=c by decide) _ _ _)

theorem extend (v p s t : Tape) (l : s.length=t.length) :
    ∃w, Same p.length w v ∧ act w (p++s)=act v p++t := by
  generalize m : s.length=k
  induction k generalizing s t with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero m,List.eq_nil_of_length_eq_zero (l.symm.trans m)]
    exact ⟨v,(Branch.sameValid _).refl _,by simp⟩
  | succ k ih =>
    obtain ⟨a,x,rfl,e⟩ := Action.split m
    obtain ⟨b,y,rfl,f⟩ := Action.split (l.symm.trans m)
    obtain ⟨z,q,g⟩ := ih a b (e.trans f.symm) e
    obtain ⟨w,h,r⟩ := extendOne z (p++a) x y
    refine ⟨w,(Branch.sameValid _).trans (h.smaller (by simp)) q,?_⟩
    rw [←List.append_assoc,←List.append_assoc,r,g]

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
