import Rule30.CompassBellCrestTempoFieldCarryRondoEnd

/-! At the terminal command the complete raw singleton is high and the very next parse is empty. The site-five tap is active low on the singleton and high on its empty successor. -/
namespace Rule30.ForwardLoom.Rondo
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay Stage crossing trace Pulse Off)
open Canal.Chime (Input key)
open Packet (Has)
open Watched.Control.Seven.Edge.Sound.Port (West)

def Popped (x : Row) (b : Int) := Binary.parse (receiver b) 4 x 0 [true]=true
def Signature (x : Row) (b : Int) := Has x (b+1) 7 0x23
def Drains (x : Row) (b : Int) :=
  let c := receiver b
  let y := Ruler.frame x 2
  Binary.table c 4 x=raw ∧
  (∀i w,Binary.parse c 4 x i w=true ↔ 0=i ∧ w=[true]) ∧
  (∀d,Binary.Move c shape x d ↔ d=1) ∧
  (∀i w,Binary.parse c 4 y i w=true ↔ 1=i ∧ w=[]) ∧
  (∀d,¬Binary.Move c shape y d) ∧
  c.tap 1=b+5 ∧ c.tap 2+2=b+5 ∧
  x (c.tap 1)=false ∧ y (c.tap 2)=true

variable {x : Row} {b : Int} {z n : Nat}

theorem startRead (a : Carol.full (receiver b) x 0) :
    ∀ i w,Binary.parse (receiver b) 4 x i w=true ↔ 0=i ∧ w=[true] :=
  a.short.read (k:=0) (u:=[true]) rfl (Binary.room rfl _)

theorem Drains.popped (a : Drains x b) : Popped x b := (a.2.1 _ _).mpr ⟨rfl,rfl⟩

theorem terminalJob (a : Pulse x (b+41)) : Drains (run x 117) b := by
  have q := reached a
  have h := past a
  have e := h.read (k:=1) (u:=[]) rfl (Nat.zero_le _)
  have g : Binary.table (receiver b) 4 (run x 117)=raw :=
    q.table.trans (Binary.read _ (loaded b) 0)
  have u := startRead q
  obtain ⟨v,k⟩ := address b
  refine ⟨g,u,?_,e,?_,v,by omega,?_,?_⟩
  · intro d
    constructor
    · rintro ⟨i,c,w,f,rfl⟩
      obtain ⟨r,t⟩ := (u _ _).mp f
      obtain ⟨s,g'⟩ := List.cons.inj t
      rw [←r,s,g',Binary.wait,show shape.sum=4 from rfl,g]
      rfl
    intro h
    refine ⟨0,true,[],(u _ _).mpr ⟨rfl,rfl⟩,?_⟩
    rw [h,Binary.wait,show shape.sum=4 from rfl,g]
    rfl
  · rintro d ⟨i,c,w,f,_⟩
    exact List.cons_ne_nil _ _ ((e _ _).mp f).2
  · rw [v,show b+5=b+1+↑(4:Nat) by omega,←(east a).2 _ (by decide)]
    decide
  rw [k,Ruler.frame,←run_add,show b+3+↑(2:Nat)=b+1+↑(4:Nat) by omega]
  have p := low (stage a (t:=119) (by decide)).2 (by decide +kernel)
  rw [←p _ (by decide +kernel)]
  decide +kernel

theorem Popped.signature (a : Popped x b) : Signature x b := by
  have v := (startRead (x:=tile b) (b:=b) (by rw [Carol.full,Fast.Clock.zero];exact fun _ _ => rfl) 0 [true]).mpr ⟨rfl,rfl⟩
  rw [Popped,Binary.parse,Fast.Clock.check,Fast.Clock.band] at a
  rw [Binary.parse,Fast.Clock.check,Fast.Clock.band] at v
  have r : Binary.bits (receiver b) 4 0 [true]=6 := by
    unfold Binary.bits Binary.capacity
    have lo : 3≤Nat.log2 9 := (Nat.le_log2 (by decide)).mpr (by decide)
    have hi : Nat.log2 9<4 := (Nat.log2_lt (by decide)).mpr (by decide)
    rw [show (receiver b).E=9 from rfl,show Nat.log2 9=3 by omega]
    rfl
  rw [r] at a v
  have l := (receiver b).decrease 2
  have h := (receiver b).decrease 3
  have m := (receiver b).decrease 4
  have p := (receiver b).decrease 5
  have f := (address b).2
  change (receiver b).tap 3<_ at l
  change (receiver b).tap 4<_ at h
  change (receiver b).tap 5<_ at m
  change (receiver b).tap 6<_ at p
  intro i e
  have u : (0x23:Nat).testBit i=(0x123:Nat).testBit i := by
    have z : ∀ j : Fin 7,(0x23:Nat).testBit j.val=(0x123:Nat).testBit j.val := by decide
    exact z ⟨i,e⟩
  have d : b+1+↑i≤(receiver b).d := by change b+1+↑i≤b+7;omega
  rw [u,←top b,v _ (by omega) d,←a _ (by omega) d]

theorem reject (a : Has x (b+1) n z) (u : 7≤n) (v : z%128≠0x23) : ¬Signature x b := by
  intro g
  apply v
  change z%2^7=0x23
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases k : i<7
  · rw [decide_eq_true k,Bool.true_and,a _ (by omega),g _ k]
  rw [decide_eq_false k,Bool.false_and,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by decide : 0x23<2^7) (Nat.pow_le_pow_right (by decide) (by omega : 7≤i)))]

end Rule30.ForwardLoom.Rondo
