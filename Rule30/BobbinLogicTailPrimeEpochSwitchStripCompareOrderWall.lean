import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderInverse

/-! At most six identity stages align the initial wall phase for
all inputs. After the last stage, the same bit continues to move
and toggle on each five-tick cycle of the periodic tail. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order
open Carrier (ray Agree)

def identity : Cell := ⟨1,0,false,false⟩

def padding (cs : List Cell) := (2*(cs.length+4*ticks cs))%7

def complete (cs : List Cell) := cs ++ List.replicate (padding cs) identity

def initial (cs : List Cell) (q : Bool) := seed (complete cs) q

theorem ticks_append (cs ys : List Cell) : ticks (cs++ys)=ticks cs+ticks ys := by
  induction cs with
  | nil => simp [ticks]
  | cons c cs ih => rw [List.cons_append,ticks,ticks,ih,Nat.add_assoc]

theorem ticks_replicate (c : Cell) (n : Nat) :
    ticks (List.replicate n c)=n*c.ticks := by
  induction n with
  | zero => simp [ticks]
  | succ n ih => rw [List.replicate_succ,ticks,ih,Nat.succ_mul,Nat.add_comm]

theorem aligned (cs : List Cell) :
    (2*(complete cs).length+8*ticks (complete cs))%14=0 := by
  rw [complete,List.length_append,List.length_replicate,ticks_append,ticks_replicate,
    show identity.ticks=32 by rfl]
  unfold padding
  omega

theorem completed (q : Bool) (cs : List Cell) : eval q (complete cs)=eval q cs := by
  have g (v : Bool) (n : Nat) : eval v (List.replicate n identity)=v := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,eval,List.foldl_cons,show identity.next v=v by cases v <;> rfl]
      exact ih
  rw [complete,eval,List.foldl_append]
  exact g _ _

theorem west (cs : List Cell) (q : Bool) (k : Nat) (l : 14+15*ticks (complete cs)≤k) :
    initial cs q (-↑k)=wall (-↑k) := by
  have g := aligned cs
  rw [initial,seed,if_pos (by omega),programWall _ _ l]
  exact periodic _ _ (by omega)

theorem before (cs rest : List Cell) (q : Bool) :
    valid (checkpoint (initial (cs++rest) q) cs)
      (rest++List.replicate (padding (cs++rest)) identity) (eval q cs) := by
  apply prefixRun
  rw [←List.append_assoc]
  exact start (complete (cs++rest)) q

theorem finalBit (cs : List Cell) (q : Bool) (m : Nat) :
    let ys := complete cs
    let n := ticks ys+5*m
    Rule30.run (initial cs q) n (2*↑ys.length+2*↑m+1-↑n)=flip (eval q cs) m := by
  have z : valid (initial cs q) (complete cs++[]) q := by
    rw [List.append_nil]
    exact start _ _
  have g := endless (prefixRun z) m
  rw [completed] at g
  have h := g.2.1
  rw [scan,checkpoint,translate,←Carrier.add] at h
  dsimp only [Prod.fst,shift,ray] at h
  rw [show 2*↑(complete cs).length+(2*↑m+1)=
    (2:Int)*↑(complete cs).length+2*↑m+1 by omega] at h
  exact h

end Rule30.WriteChain.Strip.Head.Train.Compare.Order
