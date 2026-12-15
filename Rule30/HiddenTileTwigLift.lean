import Rule30.HiddenTileTwigCheck

/-! Only the two adjacent fixed input sites are needed on the
west of each expanding strip. The initial packet determines the
whole payload used in the later comparison. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot)
open Turn (Prefix)
open Pine (Below Band put)
open Two.Feedback
open Two.Feedback.Control
open Two.Feedback.Five (packet Held)
open Recurrent (frame)

def entry := Dense.cmd 136937
def plan (i : Slot) := if i=3 then "33313" else "33331"
def warm (j : Int) : Nat → Row → Row
  | 0,y => y
  | n+1,y => warm j n (put (j-↑n) (drive n) y)
def length : Nat := 15834
def load (y : Row) := warm 0 14000 (Spruce.push (-14000) 1834 y)

variable {i : Slot} {x y : Row} {j : Int} {n : Nat} {u : Prefix}

theorem entry.safe : entry.Safe := by
  exact Dense.shielded (q:=136937) (by decide +kernel)

private theorem entry.valid : ∀ i : Slot,
    let a := Plan.Packed.join 1 19 136937 (packet (first i))
    Stride.elapsed (Stride.parse (plan i))=13 ∧
    Stride.checkSteps (start i).2 (start i).1 27 a (Stride.parse (plan i))=true := by
  decide +kernel

theorem entered (g : Held x (entry.load y) (first i)) :
    Below (frame x 1) 0 y ∧ Band (frame x 1) 0 (start i) := by
  obtain ⟨a,b⟩ := Routing.Op.readied entry.safe g.base
  have c : Packet.Has x (-19) 19 136937 := a
  have u := entry.valid i
  have h := Stride.sound (c.append g.data) u.2
  rw [u.1] at h
  constructor
  · intro k l
    have e := b k l
    change run x 13 (k+13-19)=_ at e
    rw [frame]
    rwa [show k+13-19=k-6*↑(1:Nat) by omega] at e
  intro k l
  rw [frame,h k l]
  congr 1;omega

theorem lift (a : Below x j (warm j n y)) (b : Band x j u) :
    Below (run x n) (j-↑n) y ∧ Band (run x n) (j-↑n) (rise u 0 n) := by
  induction n generalizing y with
  | zero => rw [Int.natCast_zero,Int.sub_zero];exact ⟨a,b⟩
  | succ n ih =>
    rw [warm] at a
    obtain ⟨h,v⟩ := ih a
    rw [run,rise,Nat.zero_add,show j-↑(n+1)=j-↑n-1 by omega]
    exact ⟨h.restore,h.grow v⟩

theorem rise.add (u : Prefix) (t n m : Nat) :
    rise u t (n+m)=rise (rise u t n) (t+n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [←Nat.add_assoc,rise,ih,rise,Nat.add_assoc]

theorem after (i : Slot) (n : Nat) : train i n=rise (start i) 0 (10*n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,rise.add,Nat.zero_add,←ih,train]

theorem loaded (g : Held x (entry.load (load y)) (first i)) :
    Below (run (frame x 1) 15834) (-15834) y ∧
      Strip (run (frame x 1) 15834) (-15834) 7397 (pulse i) := by
  obtain ⟨a,b⟩ := entered g
  rw [load] at a
  obtain ⟨c,p⟩ := lift a b
  rw [show (0:Int)-↑(14000:Nat)= -14000 by decide] at c p
  have z := after i 1400
  rw [show 10*1400=14000 by decide] at z
  rw [←z] at p
  have h := Spruce.travel c p
  have v := Cedar.grouped (train i 1400) 131
  rw [show 14*131=1834 by decide] at v
  rw [←v,show (-14000:Int)-↑(1834:Nat)= -15834 by decide] at h
  rw [show 15834=14000+1834 by decide,run_add]
  exact ⟨h.1,Strip.trim h.2 (verified i).1 (verified i).2⟩

end Rule30.HiddenTile.Twig
