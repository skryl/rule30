import Rule30.WatchResume

/-!
At the chosen lane, a single physical change two ticks into an
update pair reverses the bit at the end while retaining the depth.
This comparison addresses the selected site in the unchanged row.
-/
namespace Rule30.Watched.Control.Edge.Policy

open Store
open Store.Banks (Tagged)

def index (m : Bool) := if m then 15 else 1
def write (m : Bool) (x : Nat) := x ^^^ 2^(index m)

private def sectionTwo (m : Bool) :=
  Banks.expand (size m) true (Banks.expand (size m) false (seeds m (!m)))

private def restSix := [true,true,false,true,true,true]

private theorem changes : ∀ m : Bool,
    ((sectionTwo m).all fun x => !x.testBit (index m))=true ∧
    Banks.check (size m) (fun i => (seeds m m).contains i) restSix
      ((sectionTwo m).map (write m))=true := by decide +kernel

private theorem has {x : Nat} {m q : Bool} (e : x%2^(Banks.width m)∈Banks.seeds m q) :
    Tagged x m q := by
  obtain ⟨s,t⟩ := List.mem_filter.mp e
  have z := Banks.lower m
  exact ⟨s,(Banks.match_payload (initial x _) (by omega) m).trans (beq_iff_eq.mp t)⟩

private theorem unpack {x : Nat} {m q : Bool} (e : x%2^(size m)∈seeds m q) :
    ∃ y, x=begin y m ∧ Tagged y m q := by
  cases m with
  | false => exact ⟨x,rfl,has e⟩
  | true =>
    obtain ⟨i,h,r⟩ := List.mem_map.mp e
    change block i=x%2^27 at r
    refine ⟨x/128,?_,has ?_⟩
    · change x=block (x/128)
      unfold block at *
      omega
    change x/128%2^20∈Banks.seeds true q
    rw [show x/128%2^20=i by unfold block at r;omega]
    exact h

private theorem changed (r : Rail) (m : Bool) (x : Nat) :
    flip (build r x) (1+↑(index m))=build r (write m x) := by
  funext i
  by_cases h : 1≤i
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [flip,Control.right,Control.right,write,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases e : index m=j
    · simp [←e]
    rw [if_neg (by omega)]
    simp [e,Ne.symm e]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
  rw [flip,if_neg (by omega),Control.left,Control.left]

theorem perturb {x : Nat} {m : Bool} (h : Tagged x m (!m)) (cs : List Nat) :
    let s := run (launch (3::3::cs) (begin x m)) 2
    let i := (1:Int)+↑(index m)
    s i=false ∧ ∃ y, Tagged y m m ∧ Gap (flip s i) 6 (launch cs (begin y m)) := by
  let z := tick true (tick false (begin x m))
  let r := tape (restSix++plan cs)
  have even : (begin x m).testBit 0=false := by
    cases m
    · exact h.signals.1
    exact blank _
  have e : run (launch (3::3::cs) (begin x m)) 2=build r z :=
    ((Gap.single (shove r true) false _ (fun _ => even)).trans
      (Gap.single r true _ (by simp))).eq
  have f : z%2^(size m)∈sectionTwo m :=
    Banks.expanded (Banks.expanded (source h) false) true
  have a : index m<size m := by cases m <;> decide
  have v : write m z%2^(size m)∈(sectionTwo m).map (write m) := by
    have b : write m z%2^(size m)=write m (z%2^(size m)) := by
      have l : Match (write m z) (write m (z%2^(size m))) (size m) := by
        intro i hi
        rw [write,write,Nat.testBit_xor,Nat.testBit_xor,initial z _ _ hi]
      rw [l.clip]
      have c : write m (z%2^(size m))<2^(size m) :=
        Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.pow_pos (by decide)))
          (by cases m <;> decide)
      exact Nat.mod_eq_of_lt c
    rw [b]
    exact List.mem_map_of_mem f
  obtain ⟨p,k⟩ := Banks.certified restSix (plan cs) (by omega) v (changes m).2
  obtain ⟨y,d,b⟩ := unpack (m:=m) (q:=m) (by simpa using k)
  dsimp only
  rw [e,changed,Control.right]
  refine ⟨(initial z _ _ a).trans (by simpa only [Bool.not_eq_true'] using List.all_eq_true.mp (changes m).1 _ f),y,b,?_⟩
  rw [d] at p
  exact p

end Rule30.Watched.Control.Edge.Policy
