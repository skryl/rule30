import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRearmStep
import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRearmBit

/-! Every pass gives a new value to every old cell of the middle
word. At its eastern end the control is a fixed Boolean formula in
the current packet bits. -/
namespace Rule30.WriteChain.Strip.Head.Train.Rearm

private theorem source {v : Word} {x : Row} {i : Int} {b : Bool}
    (h : channel x i (b::v)) :
    Rule30.run x 256 (i+256)=(b ^^ mask v) := by
  have g : Packet.Has x i (1+2*256) (value (b::v)) :=
    fun k _ => (exactValue _ k).trans (h k).symm
  have a := (g.after (m:=1) 256 (Nat.le_refl _) 0 (by decide)).symm
  rw [Int.natCast_zero,Int.add_zero,controlled] at a
  exact a

private theorem shift {u v : Word} {x : Row} {i : Int} (h : channel x i (u++v)) :
    channel x (i+↑u.length) v := by
  intro j
  rw [show i+↑u.length+↑j=i+↑(u.length+j:Nat) by omega,h,←bit_drop,List.drop_left]

private theorem keep (u v : Word) {j : Nat} (l : j<u.length) :
    atBit (u++v) j=atBit u j := by
  induction u generalizing j with
  | nil => simp at l
  | cons a u ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (by simpa using l)

theorem update (e d : Bool) (v : Word) (p : Panel) (m : Nat)
    (u z : Word) (b : Bool) (h : middle e d v p m=u++b::z) :
    atBit (middle e d v p (m+1)) (384+u.length)=(b ^^ mask (z++(p.series m).word)) := by
  have s := body e d v p m
  rw [h,List.append_assoc,List.cons_append] at s
  have g := source (shift s)
  rw [←run_add,←Nat.mul_succ,
    show (11:Int)-128*↑m+↑u.length+256=
      11-128*↑(m+1:Nat)+↑(384+u.length:Nat) by omega,
      body] at g
  have a := length e d v p m
  rw [h,List.length_append,List.length_cons] at a
  rw [keep _ _ (by rw [length];omega)] at g
  exact g

theorem boundary (e d : Bool) (v : Word) (p : Panel) (m : Nat)
    (u : Word) (b : Bool) (h : middle e d v p m=u++[b]) :
    atBit (middle e d v p (m+1)) (384+u.length)=(b ^^ choice (p.series m)) := by
  have k := update e d v p m u [] b h
  rw [List.nil_append,edge] at k
  exact k

theorem liveCarry (e d : Bool) (v : Word) (p : Panel) (m : Nat)
    (u : Word) (b : Bool) (h : middle e d v p m=u++[b])
    (a : p.enable=true) (q : p.pin=true) (f : p.data=false) :
    atBit (middle e d v p (m+1)) (384+u.length)=(b ^^ !(p.series m).carry) := by
  obtain ⟨x,y,z⟩ := p.controls m
  rw [boundary _ _ _ _ _ _ _ h,choice,x,y,z,a,q,f]
  rfl

private theorem before {x : Row} {i : Int} {p : Panel} (h : channel x i p.word) :
    Rule30.run x 256 (i-1+256)=(x (i-1) ^^ choice p) := by
  have a : channel x (i-1) (x (i-1)::p.word) := by
    intro j
    cases j with
    | zero => rw [Int.natCast_zero,Int.add_zero];rfl
    | succ j => rw [show i-1+↑(j+1:Nat)=i+↑j by omega,h];rfl
  rw [source a,edge]

theorem endCell (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    let x := start e d v p
    let j := (10:Int)+↑v.length+256*↑m
    Rule30.run x (256*(m+1)) (j+256)=
      (Rule30.run x (256*m) j ^^ choice (p.series m)) := by
  have a := before (east e d v p m)
  rw [←run_add,←Nat.mul_succ,show (11:Int)+↑v.length+256*↑m-1=10+↑v.length+256*↑m
    by omega] at a
  exact a

namespace Panel

def count (p : Panel) := 2*p.carry.toNat+p.acc.toNat

theorem countNext (p : Panel) (a : p.enable=true) (b : p.data=false) :
    p.next.count=(p.count+1)%4 := by
  simp only [count,next,fire,a,b]
  cases p.carry <;> cases p.acc <;> rfl

theorem counting (p : Panel) (a : p.enable=true) (b : p.data=false) (m : Nat) :
    (p.series m).count=(p.count+m)%4 := by
  induction m with
  | zero =>
    rw [series,Nat.add_zero,count]
    cases p.carry <;> cases p.acc <;> rfl
  | succ m ih =>
    have q := p.controls m
    rw [series,countNext _ (q.1.trans a) (q.2.1.trans b),ih,Nat.mod_add_mod,Nat.add_assoc]

theorem four (p : Panel) : p.series 4=p := by
  cases p with
  | mk e d q s w t =>
    revert e d q s w t
    decide +kernel

end Panel
end Rule30.WriteChain.Strip.Head.Train.Rearm
