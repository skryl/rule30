import Rule30.WatchPolicies

/-!
A two-bit input chooses the signed unit update and the next data
bit independently. Every case begins by creating a new block.
On a positive starting depth, all 256 updates return at tick 120.
At zero only the subtraction cases can report.
-/
namespace Rule30.Watched.Control.Edge.Policy

open Gates (Op result)
open Store.Banks (Tagged)

variable {x : Nat} {g h : Op} {a b : Bool}

structure Proof (x : Nat) (g h : Op) (a b : Bool) : Prop where
  first : x.testBit 15=a
  second : x.testBit 16=b
  even : x.testBit 0=false
  clean : x%128≠50
  push : rises (pass x)=1
  safe : Edge.safe 30 (begin x (result g a b))=true
  last : Tagged (go 30 (begin x (result g a b))) (!(result g a b)) (result h a b)

private theorem fixed (g h : Op) (a b : Bool) : Proof (load g h a b) g h a b := by
  have p := checked g h a b
  simp only [test,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',decide_eq_true_eq] at p
  obtain ⟨⟨⟨⟨⟨⟨⟨u,v⟩,w⟩,z⟩,r⟩,s⟩,j⟩,k⟩ := p
  exact ⟨u,v,w,z,r,s,⟨j,k⟩⟩

private theorem common {y : Nat} (e : Match x y 140) (u : Bool) :
    Match (begin x u) (begin y u) 140 := by
  cases u with
  | false => exact e
  | true =>
    have f : block x%2^140=block y%2^140 := by
      have a := e.clip
      unfold block
      omega
    intro i hi
    exact (Match.same f i hi).trans (initial (block y) _ i hi).symm

theorem certified (p : present x g h a b) : Proof x g h a b := by
  have e : Match x (load g h a b) 140 := Match.same p
  have s := fixed g h a b
  obtain ⟨u,v⟩ := check_prefix (n:=20) (t:=30) (common e (result g a b))
  refine ⟨(e _ (by decide)).trans s.first,(e _ (by decide)).trans s.second,
    (e _ (by decide)).trans s.even,?_,?_,u.trans s.safe,?_⟩
  · exact fun k => s.clean (((e.restrict (show 7≤140 by decide)).clip).symm.trans k)
  · rw [local_count,(e.restrict (show 25≤140 by decide)).clip,←local_count,s.push]
  exact s.last.of_match v (Store.Banks.lower _).2

theorem inputs (p : present x g h a b) (n : Nat) :
    seed (n,x) (16+↑(7*n))=a ∧ seed (n,x) (17+↑(7*n))=b := by
  have s := certified p
  rw [show (16:Int)+↑(7*n)=1+↑(7*n+15) by omega,show (17:Int)+↑(7*n)=1+↑(7*n+16) by omega]
  exact ⟨(payload n x 15).trans s.first,(payload n x 16).trans s.second⟩

theorem pushed (p : present x g h a b) (n : Nat) :
    let y := pass x >>> 7
    valid (n+1,y) ∧ Gap (seed (n,x)) 4 (seed (n+1,y)) := by
  have s := certified p
  have e : advance (n,x)=(n+1,pass x >>> 7) := by simp [advance,s.even,s.push]
  dsimp only
  rw [←e]
  exact ⟨closed s.clean,step (fun h => Bool.false_ne_true (s.even.symm.trans h.2))⟩

theorem handoff (p : present x g h a b) (n : Nat) :
    let u := result g a b
    let y := go 30 (begin x u)
    Tagged y (!u) (result h a b) ∧ Gap (seed (n+u.toNat,x)) 120 (seed (n,y)) := by
  have s := certified p
  refine ⟨s.last,?_⟩
  have e : seed (n+(result g a b).toNat,x)=seed (n,begin x (result g a b)) := by
    simp only [seed,raw,begin,add_depth]
  rw [e]
  exact run_lift s.safe n

theorem update (p : present x g h a b) (n : Nat) :
    let u := result g a b
    ∃ y, Tagged y false (result h a b ^^ !u) ∧
      Gap (seed (n+u.toNat,x)) 120 (seed (n+(!u).toNat,y)) := by
  obtain ⟨s,r⟩ := handoff p n
  obtain ⟨y,e,v⟩ := unpacked s
  refine ⟨y,v,?_⟩
  have k : seed (n+(!(result g a b)).toNat,y)=seed (n,go 30 (begin x (result g a b))) := by
    simp only [seed,raw,add_depth,e]
  rw [k]
  exact r

theorem subtract_zero (p : present x g h a b) (e : result g a b=true) :
    ∃ j<30, First (seed (0,x)) (4*j) := by
  have t := (certified p).last
  rw [e,Bool.not_true] at t
  exact earlier (shallow t)

theorem decision (p : present x g h a b) (d : Nat) :
    alarm.eventually (seed (d,x)) ↔ d=0 ∧ result g a b=true := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro c
    have l : (result g a b).toNat≤d := by
      cases e : result g a b
      · exact Nat.zero_le _
      exact Nat.pos_of_ne_zero fun hd => c ⟨hd,e⟩
    obtain ⟨s,r⟩ := handoff p (d-(result g a b).toNat)
    rw [Nat.sub_add_cancel l] at r
    exact stays s _ (r.eventual.mp f)
  rintro ⟨rfl,e⟩
  obtain ⟨j,_,z⟩ := subtract_zero p e
  exact ⟨_,z.1⟩

end Rule30.Watched.Control.Edge.Policy
