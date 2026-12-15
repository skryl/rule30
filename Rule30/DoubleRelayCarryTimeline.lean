import Rule30.DoubleRelayCarryRows
import Rule30.DoubleRelayCarrySource

/-! All signed times of the carry program, with no intervening reports. -/
namespace Rule30.Double.Relay.Carry
open Rotor Rotor.Front.Pair.Compass Ruler
open Switch (Strip)

variable (a : Bool)

def atTick (z : Int) := world (finalWord a a true) (z-256)
def row (i : Int) := atTick a (64*i)
def value (z : Int) := if z%64=0 then (state a (z/64)).reg.tag else 0

theorem after (z : Int) (t : Nat) : run (atTick a z) t=atTick a (z+t) := by
  rw [atTick,world.after,atTick,show z-256+↑t=z+↑t-256 by omega]

theorem start : atTick a 0=launch a := rfl

theorem forward (t : Nat) : atTick a ↑t=run (launch a) t := by
  rw [← start,after,Int.zero_add]

theorem step_row (i : Int) : run (row a i) 64=row a (i+1) := by
  rw [row,after,row,show 64*i+↑(64:Nat)=64*(i+1) by omega]

theorem forever (i : Int) (n : Nat) : run (row a i) (64*n)=row a (i+n) := by
  rw [row,after,row,show 64*i+↑(64*n:Nat)=64*(i+↑n) by omega]

theorem left (i : Int) : Four.Signed.West (row a i) (Borrow.cut (i-4)+64*(i-4)) := by
  rw [row,atTick,show 64*i-256=64*(i-4) by omega]
  exact world.west _ _

/-- Appending the new instructions leaves the two old commands and
their complete moving port intact. -/
theorem shared (z : Int) : ∀ j≥z-128, atTick a z j=Pair.atTick a z j := by
  have x := pair (ready a)
  have y := Pair.ready a
  rw [← start] at x
  rw [← Pair.start] at y
  intro j hj
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=z-128+↑k := ⟨(j-z+128).toNat,by omega⟩
  by_cases h : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=↑n := ⟨z.toNat,by omega⟩
    have e := (strip_after x n k).trans (strip_after y n k).symm
    rwa [after,Pair.after,Int.zero_add,show -128+(n:Int)=n-128 by omega] at e
  obtain ⟨u,p⟩ := world.strip (finalWord a a true) (z-256) (z-128)
  obtain ⟨v,q⟩ := world.strip (Pair.last a true a) (z-128) (z-128)
  change Strip (atTick a z) (z-128) u at p
  change Strip (Pair.atTick a z) (z-128) v at q
  have e := strip_after p (-z).toNat
  have f := strip_after q (-z).toNat
  rw [after,show z+↑(-z).toNat=0 by omega,show z-128+↑(-z).toNat= -128 by omega] at e
  rw [Pair.after,show z+↑(-z).toNat=0 by omega,show z-128+↑(-z).toNat= -128 by omega] at f
  rw [power_inj ((strip_unique e x).trans (strip_unique f y).symm)] at p
  exact (p k).trans (q k).symm

theorem controller (i : Int) :
    Strip (row a i) (position i) (port (Relay.state true i)) := by
  intro k
  rw [row,shared a _ _ (by unfold position;omega)]
  exact Pair.controller a i k

theorem rightmost (i : Int) : row a i (edge i)=true ∧ ∀ j>edge i, row a i j=false := by
  rw [row,shared a _ _ (by unfold edge;omega)]
  refine ⟨(Pair.rightmost _ _).1,?_⟩
  intro j hj
  rw [shared a _ _ (by unfold edge at hj;omega)]
  exact (Pair.rightmost _ _).2 j hj

theorem history (i : Int) : Pair.history (row a i) (edge i)=a := by
  have e : Pair.suffix (row a i) (edge i)=Pair.suffix (Pair.row a i) (edge i) := by
    rw [Pair.suffix,Pair.suffix,row,Pair.row]
    congr 2
    funext k
    exact shared a _ _ (by unfold edge;omega)
  have g := Pair.branch a i
  unfold Pair.history at g ⊢
  rw [e]
  exact g

theorem station (i : Int) (h : 0≤i) (g : i≤4) :
    Reading (row a i) (state a i).reg := by
  obtain ⟨v,w,b,c,d⟩ := measure (ready a) a true
  obtain ⟨_,_,k,l,_,m⟩ := ordinary (ready a)
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega with rfl|rfl|rfl|rfl|rfl
  · rw [at_zero];exact v
  · rw [row,show (64:Int)*1=↑(64:Nat) by decide,forward,at_one];exact w
  · rw [row,show (64:Int)*2=↑(128:Nat) by decide,forward,k,at_two];exact b
  · rw [row,show (64:Int)*3=↑(192:Nat) by decide,forward,l,at_three];exact c
  rw [row,show (64:Int)*4=↑(256:Nat) by decide,forward,m,at_four];exact d

private theorem gaps (k : Nat) (hk : k<63) :
    Report (atTick a (1+↑k)) 0 ∧ Report (atTick a (65+↑k)) 0 ∧
    Report (atTick a (129+↑k)) 0 ∧ Report (atTick a (193+↑k)) 0 := by
  obtain ⟨_,b,c,d,e,_⟩ := ordinary (ready a)
  have h : run (run (launch a) 64) 1 9=a := by rw [← run_add];exact b
  have g : run (run (launch a) 192) 1 9=true := by rw [← run_add];exact e
  obtain ⟨p,q,r,s⟩ := between a a true k hk
  rw [drive h,← run_add,← run_add] at q
  rw [← c,← run_add] at r
  rw [← d,Bool.or_true,drive g,← run_add,← run_add] at s
  rw [show 1+(k:Int)=↑(1+k:Nat) by omega,show 65+(k:Int)=↑(64+(1+k):Nat) by omega,
      show 129+(k:Int)=↑(128+(1+k):Nat) by omega,
      show 193+(k:Int)=↑(192+(1+k):Nat) by omega,forward,forward,forward,forward]
  exact ⟨p,q,r,s⟩

theorem aligned (i : Int) : value a (64*i)=(state a i).reg.tag := by
  rw [value,if_pos (by omega),show 64*i/64=i by omega]

theorem track (z : Int) : Report (atTick a z) (value a z) := by
  by_cases l : z<0
  · have v : value a z=0 := by
      have := past a (z/64) (by omega)
      rw [value]
      split
      · rw [State.tag_eq_zero];omega
      rfl
    rw [v]
    apply Report.absent
    intro hit
    have e : Four.Signed.alarm.fires (Pair.atTick a z) := by
      rw [Four.Signed.alarm.iff] at hit ⊢
      intro i hi
      rw [← shared a _ _ (by omega)]
      exact hit i hi
    have f := (Pair.track _ _).2.mp e
    rw [Pair.value] at f
    split at f
    · have p := Pair.past a (z/64) (by omega)
      exact f ((State.tag_eq_zero _).mpr ⟨by omega,by omega⟩)
    exact f rfl
  by_cases u : 256<z
  · have v : value a z=0 := by
      have := future a (z/64) (by omega)
      rw [value]
      split
      · rw [State.tag_eq_zero];omega
      rfl
    rw [v,atTick,show z-256=↑(z-256).toNat by omega,world.pos,← terminal]
    exact silent a a true (by omega)
  by_cases p : z%64=0
  · obtain ⟨i,rfl⟩ : ∃ i : Int, z=64*i := ⟨z/64,by omega⟩
    rw [aligned]
    exact (station a i (by omega) (by omega)).report
  rw [value,if_neg p]
  by_cases h : z<64
  · rw [show z=1+↑(z-1).toNat by omega]
    exact (gaps a _ (by omega)).1
  by_cases b : z<128
  · rw [show z=65+↑(z-65).toNat by omega]
    exact (gaps a _ (by omega)).2.1
  by_cases c : z<192
  · rw [show z=129+↑(z-129).toNat by omega]
    exact (gaps a _ (by omega)).2.2.1
  rw [show z=193+↑(z-193).toNat by omega]
  exact (gaps a _ (by omega)).2.2.2

theorem report (i : Int) : Report (row a i) (state a i).reg.tag := by
  rw [row,← aligned]
  exact track _ _

end Rule30.Double.Relay.Carry
