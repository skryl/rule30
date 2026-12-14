import Rule30.WatchStaggerSchedule
import Rule30.WatchStaggerChange

/-!
A one-cell intervention reverses the count decision and selects
the other digital operand. It can occur arbitrarily far from the
stationary receiver and after arbitrarily many earlier visits.
-/
namespace Rule30.Watched.Control.Twelve.Stagger

open Store

private theorem same (n x y : Nat) : Match (pack n x) (pack n y) (12*n) := by
  intro i hi
  have a (z : Nat) : (pack n z).testBit i=(1992:Nat).testBit (i%12) := by
    have k : Match (pack n z >>> (12*(i/12))) 1992 12 :=
      Match.same (count n z (by omega))
    have e := k (i%12) (by omega)
    rw [Nat.testBit_shiftRight,show 12*(i/12)+i%12=i by omega] at e
    exact e
  exact (a x).trans (a y).symm

theorem toggle (d r x : Nat) (cs : List Nat) :
    flip (start d r x cs) (marker d)=start d r (switch x) cs := by
  unfold marker
  have site (y i : Nat) : start d r y cs (1+↑(12*d+i))=y.testBit i := by
    rw [start,launchBits,Control.right,←Nat.testBit_shiftRight,extract]
  funext i
  rw [flip]
  by_cases h : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [if_neg (by omega),start,start,launchBits,launchBits,Control.left,Control.left]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  by_cases lt : j<12*d
  · rw [if_neg (by omega),start,start,launchBits,launchBits,Control.right,Control.right]
    exact same _ _ _ j lt
  obtain ⟨k,rfl⟩ : ∃ k,j=12*d+k := ⟨j-12*d,by omega⟩
  rw [site,site,switch,Nat.testBit_xor,show 1=2^0 by decide,Nat.testBit_two_pow]
  by_cases a : k=0
  · rw [if_pos (by omega)];simp [a]
  rw [if_neg (by omega)]
  simp [a,Ne.symm a]

variable {x k : Nat} {a b c u v : Bool}

private theorem lead (p : 0<k) (x : Nat) (cs : List Nat) :
    ∃ tail, Gap (start k k x cs) 3 (launchBits tail (act 2 (pack k x))) := by
  have q : (pack k x).testBit 0=false := by
    rw [show k=k-1+1 by omega,pack]
    exact blank _
  have e : allowed (op 2) (pack k x)=true := by simp [op,allowed,List.replicate_succ,q]
  rw [start,program,commands,show 10*k=10*k-1+1 by omega,
    List.replicate_succ,plan,List.flatMap_cons,List.append_assoc]
  exact ⟨_,execute e _⟩

private theorem changed (h : Word x true u v) :
    (switch x).testBit 0=false ∧ (act 2 (switch x)).testBit 0=true := by
  have m : Match (switch x) (switch (pattern true u v)) 4 := by
    intro i hi
    rw [switch,switch,Nat.testBit_xor,Nat.testBit_xor,Match.same (n:=43) h i (by omega)]
  rw [m 0 (by decide),act_match (n:=1) 2 m 0 (by decide)]
  cases u <;> cases v <;> decide

theorem Word.effects (h : Word x true u v) (p : 0<k) (cs : List Nat) :
    let z := start k k x cs
    z (marker k)=true ∧ Depth z k ∧ Depth (run z 3) (k-1) ∧
      Depth (run (flip z (marker k)) 3) k := by
  obtain ⟨a,t,_⟩ := h.values (k:=k) (Control.right (tape (program k cs)) _)
  dsimp only
  refine ⟨t,a,?_,?_⟩
  · obtain ⟨y,f,j⟩ := h.amount (k-1)
    rw [Nat.sub_add_cancel p] at j
    obtain ⟨tail,q⟩ := lead p x cs
    rw [q.eq,j]
    exact ⟨y,f,Control.right _ _⟩
  rw [toggle]
  obtain ⟨tail,q⟩ := lead p (switch x) cs
  obtain ⟨l,w⟩ := changed h
  rw [q.eq,(carry l k).2]
  refine ⟨_,?_,Control.right _ _⟩
  intro j
  have e := Match.same (n:=12) j 0 (by decide)
  rw [w] at e
  contradiction

theorem Word.alternate_load (h : Word x true u v) (p : 6≤k) (cs : List Nat) :
    let z := after (switch x) k
    Held (output z) (Quarter.first u k) ∧
    Gap (start k k (switch x) cs) (30*k+88) (input cs (output z)) := by
  obtain ⟨l,w,j⟩ := h.reroute p
  have t := paired (n:=k) (k:=0) (x:=switch x) (y:=after (switch x) k)
    (by rw [Nat.zero_add];exact l) (by rw [Nat.zero_add];exact w) 0 cs
  rw [Nat.zero_add,Nat.add_zero] at t
  obtain ⟨e,f⟩ := j.decode cs
  exact ⟨e,t.trans f⟩

theorem Word.operands (h : Word x true u v) (k : Nat) (cs : List Nat) :
    let z := run (start k k x cs) (30*k)
    z 23=Quarter.first u k ∧ z 36=Quarter.second u v k := by
  obtain ⟨p,q⟩ := h.drain k 0
  have t := paired p q 0 cs
  rw [Nat.zero_add,Nat.add_zero] at t
  obtain ⟨_,_,j,f,_⟩ := (h.advance k).values (k:=0) (Control.right (tape (program 0 cs)) _)
  dsimp only
  rw [t.eq]
  exact ⟨j,f⟩

private theorem outcome {w : Nat} {q : Bool} {s : Row} {t : Nat}
    (a : Held w q) (g : Gap s t (input probe w)) :
    alarm.eventually s ↔ q=true := by
  rw [g.eventual]
  cases q
  · exact iff_of_false (skip a.value) (by decide)
  exact iff_of_true ⟨_,(take a.value).1⟩ rfl

theorem Word.choice (h : Word x true u v) (p : 6≤k) :
    let z := start k k x probe
    let w := flip z (marker k)
    let y := run z (30*k)
    run z (30*k+88) 2=y 36 ∧ run w (30*k+88) 2=y 23 ∧
    (alarm.eventually z ↔ y 36=true) ∧ (alarm.eventually w ↔ y 23=true) := by
  obtain ⟨j,t⟩ := h.close k probe
  obtain ⟨f,g⟩ := h.alternate_load p probe
  obtain ⟨l,r⟩ := h.operands k probe
  dsimp only
  rw [toggle,t.eq,g.eq,l,r,stored _ j,stored _ f,outcome j t,outcome f g]
  simp

theorem decisive (h : Has x true b c) (r : Nat) (p : 6≤k) :
    let s := launchPair (k+r) (k+r) x probe
    let z := run s (stamp r)
    let w := flip z (marker k)
    let y := run z (30*k)
    z (marker k)=true ∧ Depth z k ∧ Depth (run z 3) (k-1) ∧ Depth (run w 3) k ∧
    run z (30*k+88) 2=y 36 ∧ run w (30*k+88) 2=y 23 ∧
    (alarm.eventually s ↔ y 36=true) ∧ (alarm.eventually w ↔ y 23=true) := by
  have t := checkpoint h r k k probe
  rw [Nat.add_comm r k] at t
  have j := h.begin.2.advance r
  obtain ⟨i,l,m,n⟩ := j.effects (show 0<k by omega) probe
  dsimp only
  rw [t.eq,t.eventual]
  exact ⟨i,l,m,n,j.choice p⟩

end Rule30.Watched.Control.Twelve.Stagger
