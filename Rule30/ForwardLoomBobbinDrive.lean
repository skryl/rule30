import Rule30.ForwardLoomBobbinCompile

/-! Queue exhaustion is preserved with exact lag. Every finite
one-index FIFO state can be reached from X/Y records in two sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo
open HiddenTile.Ivy.Fifo (Word line)

theorem noEarly (w : Word) (k : Nat) (l : k<w.length) : line source w k≠[] :=
  (offset w w [] 0 k (List.append_nil _).symm l).1 ∘
    fun h=>by rwa [Nat.zero_add]

theorem working (w : Word) (t : Nat) (l : t<lag w+w.length) :
    line source (compiled w) t≠[] := by
  let v := [false,false,false,false]++stretch w
  let u := 10*(code w).length+1
  have e : line source (compiled w) u=v := (printedAt (code w)).trans (printedCode w)
  have a : u+v.length=lag w+w.length := by
    rw [show v.length=4+(stretch w).length by unfold v;rw [List.length_append];rfl,stretchLength]
    unfold u lag
    rw [codeLength];omega
  by_cases b : u≤t
  · have h := (offset _ v [] u (t-u) (e.trans (List.append_nil _).symm) (by omega)).1
    rwa [Nat.add_sub_of_le b] at h
  intro h
  have f := blank _ t (u-t) h
  rw [Nat.add_sub_of_le (by omega),e] at f
  contradiction

theorem shifted (w : Word) (t : Nat) :
    line source (compiled w) t=[] ↔ lag w≤t ∧ line source w (t-lag w)=[] := by
  by_cases h : lag w+w.length≤t
  · have a := continued w (t-lag w) (by omega)
    rw [Nat.add_sub_of_le (by omega)] at a
    rw [a,and_iff_right (by omega)]
  exact iff_of_false (working w _ (by omega)) fun ⟨l,p⟩=>noEarly w _ (by omega) p

theorem equivalent (w : Word) :
    (∃t,line source (compiled w) t=[]) ↔ ∃t,line source w t=[] := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨_,((shifted _ _).mp h).2⟩
  rintro ⟨t,h⟩
  exact ⟨lag w+t,(shifted _ _).mpr ⟨by omega,by rwa [Nat.add_sub_cancel_left]⟩⟩

def distance (p q : Digit) := (q.val+5-p.val)%5

def steer (p q : Digit) : Tape → Word
  | [] => List.replicate (distance p q) false
  | r::rs => List.replicate (distance p (r+4)) false ++ true::steer (r+4) q rs

theorem pad (p q : Digit) (u : Word) :
    count p (List.replicate (distance p q) false++u)=count q u := by
  have a : (fun u=>count p (List.replicate (distance p q) false++u)) =
      (fun u=>count q u) := by
    have g (n : Nat) (q : Digit) :
        (fun u=>count q (List.replicate n false++u))=(fun u=>count (q+phase n) u) := by
      induction n generalizing q with
      | zero =>
        have a (j : Digit) : j+phase 0=j := by decide +revert
        rw [a];rfl
      | succ n ih =>
        have c (j d : Digit) : j+1+d=j+(d+1) := by decide +revert
        rw [phase.add,←c,←ih,List.replicate_succ]
        rfl
    rw [g,show p+phase (distance p q)=q by decide +revert]
  exact congrFun a u

theorem chosen (p q : Digit) (xs : Tape) : count p (steer p q xs)=⟨q,xs⟩ := by
  induction xs generalizing p with
  | nil => rw [steer,←List.append_nil (List.replicate _ _),pad];rfl
  | cons r rs ih =>
    rw [steer,pad,count,ih,show r+4+1=r by decide +revert]
    rfl

theorem reach (s : State) :
    read (load (steer 1 s.write s.ones)) (10*(steer 1 s.write s.ones).length+1)=s := by
  rw [←time,exact,transduction,chosen]

theorem cost (p q : Digit) (xs : Tape) :
    (steer p q xs).length≤5*xs.length+4 := by
  induction xs generalizing p with
  | nil =>
    rw [steer,List.length_replicate,List.length_nil,distance];omega
  | cons r rs ih =>
    rw [steer,List.length_append,List.length_replicate,List.length_cons,List.length_cons,distance]
    have := ih (r+4)
    omega

end Rule30.ForwardLoom.Bobbin.Fifo
