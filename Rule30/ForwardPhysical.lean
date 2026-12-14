import Rule30.ForwardCommands
import Rule30.ForwardEncoding

/-!
Ordinary Rule 30 runs from a finite initial word between the fixed
periodic backgrounds. The input bits are the literal NOR/OR choices
for the first successive records. No changes during execution.
-/
namespace Rule30.Twin.Dual.Bank.Gate
open RingScan

variable (w : Wall) (s : Pair) (p : List Bool)

def size (w : Wall) (p : List Bool) := w.onset+w.length*limit p.length

def encoding (w : Wall) (s : Pair) : Encoding :=
  wrap w.periodWord (size w) (initialRow s)

theorem period_read (m : Nat) : w.periodWord.read m=initialRow s p (size w p+m) := by
  have h := Nat.le_mul_of_pos_left (limit p.length) w.positive
  have a : w.periodWord.read m=wallpaper (w.onset+m%w.length) := by
    simp [Wall.periodWord,Period.read]
  rw [a,cutoff s p _ (by unfold size;omega)]
  have q : size w p+m=w.onset+m%w.length+w.length*(limit p.length+m/w.length) := by
    have := Nat.div_add_mod m w.length
    rw [size,Nat.mul_add]
    omega
  rw [q,w.period.multiple _ _ (by omega)]

theorem row_eq : (encoding w s).row p=row (initialRow s p) := unwrap p (period_read w s p)

def point (w : Wall) (s : Pair) (p : List Bool) (m r j : Nat) :=
  run ((encoding w s).row p) (stamp 0 m r) ((stamp 0 m r:Int)-↑j)

theorem observed (m r : Nat) : point w s p m r=visible s p m r := by
  funext j
  rw [point,row_eq,visible,physical]

theorem machine {i m : Nat} (a : i≤m) :
    let t := base 0 i
    let x := point w s p m 0
    let y := point w s p m 2
    let z := point w s p m 6
    let u := ports x t
    let c := x (t+14)
    let next := point w s p (m+1) 0
    let j := base 0 (i+1)
    u=stateAt s p i ∧
    c=(p[i]?).getD (!(u.a && u.b)) ∧
    y (t+32)=(if c then (u.a || u.b) else !(u.a || u.b)) ∧
    y (t+34)=(y (t+32) ^^ u.b) ∧
    ports z (t+70)=⟨y (t+32),y (t+34)⟩ ∧
    z (t+84)=(!(y (t+32) && y (t+34))) ∧
    (∀ k<110,next (t+k)=x (t+k)) ∧
    ports next j=ports z (t+70) ∧
    (p.length≤i+1 → next (j+14)=z (t+84)) := by
  dsimp only
  rw [observed,observed,observed,observed]
  obtain ⟨d,e,f,g,_,l⟩ := operates s p a
  obtain ⟨b,h,u,v,q⟩ := next_value s p a
  refine ⟨d,by rw [d,e];rfl,b,h,u,by rw [l,f,g];rfl,?_,v,fun r => (q r).1⟩
  intro k z
  have t : base 0 i+110≤span 0 m := wider 0 a
  exact retained 0 _ (Nat.le_succ m) _ _ (by omega)

end Rule30.Twin.Dual.Bank.Gate
