import Rule30.CanalAncestryEight

/-! A spatial clock mark for the five-site warning. The extra initial
link guarantees a clean start. No tick count enters the detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry.Eight
open Packet

def mark (x : Row) (b : Int) := Has x (b-5) 6 0x17 ∧ x (b+5)=true

variable {x : Row} {b : Int} {p t : Nat}

theorem phase (l : Lower x b p) : Has x (b-5) 6 0x17 ↔ p%13=3 := by
  have a : ∀ q : Fin 13,
      (∀ i : Fin 6,(0x17:Nat).testBit i.val=ground q.val (5-i.val)) ↔ q.val=3 := by
    decide +kernel
  have k := a ⟨p%13,by omega⟩
  simp only [ground,field,Nat.mod_mod] at k
  constructor
  · intro w
    apply k.mp
    intro i
    have g := w i.val i.isLt
    rw [show b-5+↑i.val=b-↑(5-i.val:Nat) by omega,l] at g
    exact g
  intro h i hi
  rw [show b-5+↑i=b-↑(5-i:Nat) by omega,l]
  exact k.mpr h ⟨i,hi⟩

private theorem cone (l : Lower x b p) (n i : Nat) (h : n≤i) :
    run x n (b-↑i)=ground (p+n) i := by
  induction n generalizing i with
  | zero => exact l _
  | succ n ih =>
    obtain ⟨i,rfl⟩ : ∃ j,i=j+1 := ⟨i-1,by omega⟩
    rw [run,Rule30.step,show b-↑(i+1:Nat)-1=b-↑(i+2:Nat) by omega,
      show b-↑(i+1:Nat)+1=b-↑i by omega,ih _ (by omega),ih _ (by omega),
      ih _ (by omega),←Nat.add_assoc]
    have e : ∀ a b c : Bool, localRule (localRule a b c) b c=a := by decide
    rw [ground,back (p+n) (i+1)]
    exact e (ground (p+n+1) (i+1)) (ground (p+n) (i+1)) (ground (p+n) i)

theorem initial (l : Lower x (b+41) p) : Quiet x b 40 := by
  intro t ht
  have a := (lower (b+41) (p+t) 0).behind
  rw [hit,show b+41-41+1=b+41-↑(40:Nat) by omega,
    show b+41-41=b+41-↑(41:Nat) by omega,lower,lower] at a
  rw [hit,show b=b+41-↑(41:Nat) by omega,
    show b+41-↑(41:Nat)+1=b+41-↑(40:Nat) by omega,cone l _ 41 (by omega),
    cone l _ 40 (by omega)]
  exact a

theorem inner (l : Lower x (b+41) p) : Lower x b (p+1) := by
  simpa using l.west

theorem initialMark (l : Lower x (b+41) p) (k : t<32) : ¬mark (run x t) b := by
  rintro ⟨a,u⟩
  have q : Quiet x b t := fun i h => initial l i (by omega)
  have e := (phase (wall (inner l) q)).mp a
  have h : ground 2 36=false := by decide +kernel
  have d : ground (p+t) 36=ground 2 36 := by
    simp only [ground,field,show (p+t)%13=2 by omega]
  rw [show b+5=b+41-↑(36:Nat) by omega,cone l _ 36 (by omega),d,h] at u
  contradiction

open QueueVeto.Contact (Onset)

theorem fires (l : Lower x (b+41) p) (q : Quiet x b t) (m : mark (run x t) b) :
    First x b (t+8) := by
  have k : 32≤t := Nat.le_of_not_lt fun h => initialMark l h m
  have g := inner l
  exact (exact g q k ((phase (wall g q)).mp m.1)).mpr m.2

theorem notice (l : Lower x (b+41) p) (f : First x b t) :
    40≤t ∧ Onset (fun i => mark (run x i) b) (t-8) := by
  have d : 40≤t := Nat.le_of_not_lt fun h => initial l t h f.1
  have g := inner l
  have e := (synchronizes g f (by omega)).1
  have q : Quiet x b (t-8) := fun i h => f.2 _ (by omega)
  have a : (p+1+(t-8))%13=3 := by omega
  refine ⟨d,⟨(phase (wall g q)).mpr a,(exact g q (by omega) a).mp ?_⟩,?_⟩
  · rw [show t-8+8=t by omega]
    exact f
  intro j hj v
  have h := fires l (t:=j) (fun i h => f.2 i (by omega)) v
  exact f.2 _ (by omega) h.1

/-- The first 111010????1 is exactly eight ticks before the first
01 at the station. Neither test needs a timer. -/
theorem clockFree (l : Lower x (b+41) p) :
    Onset (fun i => mark (run x i) b) t ↔ First x b (t+8) := by
  constructor
  · intro h
    apply fires l _ h.1
    intro j hj v
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have z : First x b j := ⟨v,fun i r => ih i r (by omega)⟩
      exact h.2 _ (by omega) (notice l z).2.1
  intro h
  simpa only [Nat.add_sub_cancel] using (notice l h).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry.Eight
