import Rule30.LampStopInputPath

/-!
A delayed turn necessarily uses the same physical control site twice.
At the last two boundaries it is first the second cell of 00 and
then the first cell of 11. Each write is necessary for detection.
-/
namespace Rule30.LampStop
open Packet Plan.Packed Quick.Seven.Library.Steer Quick.Seven.Library.Steer.Motor
open Quick.Seven.Library.Steer.Motor.Signal
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

variable {x : Row} {j : Int} {w n : Nat}

private def other : List (Nat × Nat) := [(1,0),(2,1),(3,7),(4,11),(5,3)]

private theorem exclude : ∀ i : Fin 16, i.val ≠ 12 →
    Cone.variableTest 14 (join 1 10 0x2a9 i.val) 11 5 other=true := by
  decide +kernel

private theorem mismatch {p : Nat × Nat} (hp : p ∈ other) :
    ∃ i<min p.1 5, p.2.testBit i ≠ (19:Nat).testBit i := by
  refine ⟨p.1-1,?_⟩
  simp only [other,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide

private theorem low (h : Ready x j w) (i k : Nat) (l : i<k) :
    x (j+30+↑i)=(w%2^k).testBit i := by
  rw [h.data,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

private theorem before (h : Ready x j w) (r : Ready (run x 11) (j+1) n)
    (b : n%32=19) : w%16=12 := by
  apply Classical.byContradiction
  intro bad
  have start : Has x (j+20) 10 0x2a9 := by
    have q : ∀ i : Fin 10, (0x2a9:Nat).testBit i.val=cruise.testBit (20+i.val) := by
      decide
    intro i l
    rw [q ⟨i,l⟩,h.head.word _ (by omega)]
    dsimp only
    congr 1
    omega
  have tail : Has x (j+20+↑(10:Nat)) 4 (w%16) := by
    intro i l
    rw [show j+20+↑(10:Nat)=j+30 by omega]
    exact (low h _ _ l).symm
  obtain ⟨p,hp,a⟩ := Cone.variableChoices (start.append tail)
    (exclude ⟨w%16,by omega⟩ bad)
  obtain ⟨i,l,e⟩ := mismatch hp
  apply e
  rw [a _ l,show j+20+↑(11:Nat)=j+1+30 by omega,low r _ 5 (by omega)]
  rw [show n%2^5=19 from b]

/-- Two of the three trigger codes are only available on the initial row. -/
theorem last (h : Ready x j w) (miss : trigger w=false)
    (r : Ready (run x 11) (j+1) n) (turn : done n) : w%16=12 ∧ n%32=19 := by
  have first : run x 11 (j+31)=true → run x 11 (j+32)=true := by
    rcases fresh h miss with a|a|a
    · exact fun _ => a.2
    · exact fun _ => a.2.1
    simp [a.1]
  rw [show j+31=j+1+30+↑(0:Nat) by omega,show j+32=j+1+30+↑(1:Nat) by omega,
      low r _ 2 (by decide),low r _ 2 (by decide)] at first
  have neq : n%4 ≠ 1 := by
    intro bad
    rw [show n%2^2=1 from bad] at first
    exact (show ¬ ((1:Nat).testBit 0=true → (1:Nat).testBit 1=true) by decide) first
  have b : n%32=19 := by
    unfold done trigger at turn
    have q := of_decide_eq_true turn
    omega
  exact ⟨before h r b,b⟩


/-- Any earlier comparison reaches exactly this write. -/
def Needed (x : Row) (j : Int) (n : Nat) (p : Int) : Prop :=
  Restore (run x (11*n)) (j+↑n) p ∧
  ∀ m≤n, trial x j m (11*(n+1)) p ≠ run x (11*(n+1)) p ∧
    Operand.copy x j m (11*(n+1)) p ≠ run x (11*(n+1)) p

private theorem needed (h : Ready x j w) (far : 19≤j) (on : heard x)
    (l : live w (n+1)) {p : Int}
    (e : shut (run x (11*(n+1))) (j+↑n+1) p ≠ run x (11*(n+1)) p) :
    Needed x j n p := by
  obtain ⟨a,q,f⟩ := path h far on l
  obtain ⟨b,s,g⟩ := Operand.influence h far on l
  rw [Nat.mul_succ,run_add] at e
  have eq : p=a := Classical.byContradiction (fun z => e (q.2.2.1 p z))
  have eq' : p=b := Classical.byContradiction (fun z => e (s.2.2.1 p z))
  subst a b
  exact ⟨q,fun m le => ⟨f m le,g m le⟩⟩

/-- A delayed turn rereads and overwrites the very same cell on the
last two completed eastward moves. The site depends on the turn index,
while the detector remains fixed at zero. -/
theorem returnSite (h : Ready x j w) (far : 19≤j) (l : live w (n+2))
    (turn : done (word w (n+2))) :
    let p := j+↑n+32
    let t := 11*n
    run x (t+9) p=true ∧ run x (t+10) p=false ∧ run x (t+11) p=false ∧
    run x (t+21) p=false ∧ run x (t+22) p=true ∧
    Needed x j n p ∧ Needed x j (n+1) p := by
  have y : heard x := (exactSignal h far).mpr ⟨_,turn⟩
  have l1 : live w (n+1) := fun i hi => l i (by omega)
  have a := (h.passes far (n:=n) (fun i hi => l i (by omega))).1
  have b := (h.passes far l1).1
  have c := (h.passes far l).1
  have ma : trigger (word w n)=false := Bool.eq_false_iff.mpr (l n (by omega))
  have mb : trigger (word w (n+1))=false := Bool.eq_false_iff.mpr (l (n+1) (by omega))
  rw [show n+2=n+1+1 by omega] at c
  rw [Nat.mul_succ,run_add,Int.natCast_succ,←Int.add_assoc] at c
  obtain ⟨u,v⟩ := last b mb c turn
  have e := low b 1 4 (by decide)
  have f := low c 0 5 (by decide)
  rw [show word w (n+1)%2^4=12 from u,show (12:Nat).testBit 1=false by decide,
      show j+↑(n+1:Nat)+30+↑(1:Nat)=j+↑n+32 by omega] at e
  rw [show word w (n+2)%2^5=19 from v,show (19:Nat).testBit 0=true by decide,
      show j+↑(n+1:Nat)+1+30+↑(0:Nat)=j+↑n+32 by omega,←run_add,←Nat.mul_succ] at f
  have p : Needed x j n (j+↑n+32) := by
    apply needed h far y l1
    rw [shut,if_neg (by omega),if_pos (by omega),e]
    decide
  have q : Needed x j (n+1) (j+↑n+32) := by
    apply needed h far y l
    rw [shut,if_pos (by omega),f]
    decide
  have t := (gate b mb).leftBefore
  rw [show j+↑(n+1:Nat)+31=j+↑n+32 by omega,←run_add,
      show 11*(n+1)+10=11*n+21 by omega] at t
  rw [Nat.mul_succ,run_add] at e
  rw [show 11*(n+1+1)=11*n+22 by omega] at f
  rcases fresh a ma with g|g|g
  · rw [g.2] at e
    contradiction
  · rw [g.2.1] at e
    contradiction
  dsimp only
  rw [run_add,run_add,run_add]
  exact ⟨g.2.2.1,g.2.2.2,e,t,f,p,q⟩

end Rule30.LampStop
