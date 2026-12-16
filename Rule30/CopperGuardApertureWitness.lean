import Rule30.CopperGuardApertureLimit

/-! A simple finite patch attains all thirteen literal misses,
then keeps the Reed gate waiting on other inputs before a real
acceptance at the twenty-ninth visit. -/
namespace Rule30.Copper.GuardAperture
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1000000
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
open Center.Masks (word_next)
open GuardReed (Rest Head fires reset transit)

open Packet (Has evolve)
open GuardReed (test retain)

def data : Nat := 0x47a495bf345d96522f9cecaf743b2408
def support : Nat :=
  0xb4841f4627477be47839b9948797ce216b7969083e8c4e8ef7c8f07373290f2f9c42d6f2d2107

def feed := Plan.Packed.join 1 308 support data
def byte (j : Nat) := (evolve feed (11*j) >>> (308-11*j)) % 256
def seed (b : Int) : Row :=
  fun i => if i<b then bit (119+(i-b)) else data.testBit (i-b).toNat
def Loaded (x : Row) (b : Int) := Base x b 119 ∧ Has x b 316 data

variable {x : Row} {b : Int} {j : Nat}

theorem installed (b : Int) : Loaded (seed b) b := by
  constructor
  · intro i l
    rw [seed,if_pos l]
  intro i _
  rw [seed,if_neg (by omega),show (b+↑i-b).toNat=i by omega]

theorem Loaded.cone (g : Loaded x b) : Has x (b-308) 624 feed := by
  have q : ∀i : Fin 308,support.testBit i.val=bit (-189+↑i.val) :=
    by decide +kernel
  have r : Has x (b-308) 308 support := by
    intro i u
    rw [q ⟨i,u⟩,g.1 _ (by omega)]
    dsimp only
    congr 1
    omega
  apply r.append (m:=316) (b:=data)
  rw [show b-308+↑(308:Nat)=b by omega]
  exact g.2

theorem Loaded.read (g : Loaded x b) (l : j<29) :
    word (run x (11*j)) b 8=byte j := by
  have z := g.cone.after (11*j) (m:=624-2*(11*j)) (by omega)
  apply Nat.eq_of_testBit_eq
  intro i
  unfold byte
  rw [show 256=2^8 by decide,Nat.testBit_mod_two_pow]
  by_cases u : i<8
  · rw [decide_eq_true u,Bool.true_and,word_bit _ _ u,Nat.testBit_shiftRight,
      z _ (by omega)]
    congr 1;omega
  rw [decide_eq_false u,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem table : ∀j : Fin 29,
    byte j.val%16=8 ∧ (byte j.val=136 ↔ j.val=28) ∧
    (j.val<13 → byte j.val=8) ∧ (j.val=13 → byte j.val=248) := by
  decide +kernel

theorem Loaded.gate (g : Loaded x b) (l : j<29) :
    word (run x (11*j)) b 4=8 ∧ (test x b j ↔ j=28) := by
  have q := table ⟨j,l⟩
  have v := Port.shrink (run x (11*j)) b 8 4 (by decide)
  rw [g.read l] at v
  have a := v.symm.trans q.1
  refine ⟨a,?_⟩
  have u := g.read l
  rw [GuardReed.packed,a] at u
  rw [←show byte j=136 ↔ j=28 from q.2.1]
  unfold test fires
  omega

theorem Loaded.ready (g : Loaded x b) : Rest x b :=
  ⟨g.1,(g.gate (j:=0) (by decide)).1⟩

theorem Loaded.trigger (g : Loaded x b) : GuardReed.onset x b 28 :=
  ⟨(g.gate (by decide)).2.mpr rfl,fun j v h =>
    absurd ((g.gate (by omega)).2.mp h) (by omega)⟩

theorem Loaded.saturates (g : Loaded x b) : Streak x b 13 := by
  intro i l
  refine ⟨retain g.ready (fun j v => g.trigger.2 j (by omega)),?_⟩
  exact (g.read (by omega)).trans ((table ⟨i,by omega⟩).2.2.1 l)

theorem Loaded.changed (g : Loaded x b) :
    word (run x 143) b 8=248 ∧ ¬test x b 13 :=
  ⟨(g.read (j:=13) (by decide)).trans ((table ⟨13,by decide⟩).2.2.2 rfl),
   g.trigger.2 13 (by decide)⟩

theorem sharp (b : Int) (m : Nat) : (∃x,Streak x b m) ↔ m≤13 := by
  constructor
  · rintro ⟨x,g⟩
    apply Classical.byContradiction
    intro h
    exact limit (x:=x) (b:=b) (fun j u => g j (by omega))
  intro l
  exact ⟨seed b,fun j u => (installed b).saturates j (by omega)⟩

theorem varied (g : Rest x b) (k : Nat) (v : ∀i<k+14,¬test x b i) :
    ∃j<14,GuardReed.input (run x (11*(k+j))) b≠0 ∧
          GuardReed.input (run x (11*(k+j))) b≠8 := by
  apply Classical.byContradiction
  intro e
  apply limit (x:=run x (11*k)) (b:=b)
  intro j l
  rw [←run_add,←Nat.mul_add]
  have r := retain (k:=k+j) g (fun i h => v i (by omega))
  have f : GuardReed.input (run x (11*(k+j))) b=0 := by
    apply Classical.byContradiction
    intro z
    exact e ⟨j,l,z,v _ (by omega)⟩
  refine ⟨r,?_⟩
  rw [GuardReed.packed,r.2,f]

theorem Loaded.alarm (n : Nat) (g : Loaded x (81+143*↑n)) :
    Column.Heartbeat.breaks x (479+286*n) := by
  let A : Int := 88+143*↑n
  have f : GuardReed.Fits 0 A := by unfold GuardReed.Fits A;omega
  have y : Loaded (run x 0) (A-7) := by
    rw [run,show A-7=81+143*↑n by unfold A;omega]
    exact g
  rw [Column.Heartbeat.first_miss (GuardReed.armed f y.ready)]
  have v := GuardReed.received f y.ready y.trigger
  rwa [show GuardReed.due 0 A+11*28+1=479+286*n+1 by
    unfold GuardReed.due A;omega] at v

end Rule30.Copper.GuardAperture
