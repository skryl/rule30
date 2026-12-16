import Rule30.PentaTollEastClock

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! On the immediate branch, two known cells 01 are followed
by three ordinary, unrestricted cells. The first ray after two
ticks reads b AND (c OR d). -/
open Plan.Packed (pack pack_bit pack_lt)
open Holly.Home.Nine.Edge (Prefix)

def group (x : Row) := pack (fun k => x (428+↑k)) 3
def gateBit (v : Nat) := v.testBit 0 && (v.testBit 1 || v.testBit 2)
def code (i : Branch) := join 1 426 (evolve calm (wait (label i))) (cover (label i))
def Set (x : Row) (i : Branch) :=
  Contact x (label i) ∧ Strip x 0 426 face ∧ (label i=0 → i.val=(mouth x).toNat)

theorem fromRaw (x : Row) : gateBit (group x)=mouth x := by
  rw [gateBit,group,pack_bit,pack_bit,pack_bit]
  rfl

theorem rawCells (x : Row) : Has x 428 3 (group x) := by
  intro k l
  simp [group,pack_bit,l]

theorem immediate (i : Branch) (v : Fin 8) (z : label i=0)
    (c : i.val=(gateBit v.val).toNat) :
    agree 427 (evolve (join 1 428 (code i) v.val) 2) (jam i)=true ∧
    (jam i).testBit 426=gateBit v.val := by
  revert c z
  decide +revert +kernel

variable {x : Row} {i : Branch}

theorem first (h : Has x 0 428 (code i)) (z : label i=0) (c : i.val=(mouth x).toNat) :
    Has (Ruler.frame x 2) 0 427 (jam i) ∧ Ruler.frame x 2 426=mouth x := by
  let v : Fin 8 := ⟨group x,pack_lt _ _⟩
  have r : gateBit v.val=mouth x := fromRaw x
  have f := immediate i v z (c.trans (congrArg Bool.toNat r.symm))
  have a := ((h.append (rawCells x)).after (m:=427) 2 (by decide)).replace
    (Nat.le_refl _) f.1
  have m : Has (Ruler.frame x 2) 0 427 (jam i) := by
    intro k l
    rw [Ruler.frame,show 0+↑k+↑(2:Nat)=(0:Int)+↑(2:Nat)+↑k by omega]
    exact a k l
  exact ⟨m,(m 426 (by decide)).symm.trans (f.2.trans r)⟩

theorem faceCalm : ∀r : Fin 426,face.testBit r.val=calm.testBit r.val := by decide +kernel

theorem Set.pre (h : Set x i) {t : Nat} (a : t≤wait (label i)) :
    ∀j,0≤j → j<426 → Ruler.frame x t j=Ruler.frame (Ivy.word calm) t j := by
  induction t with
  | zero =>
    intro j l u
    rw [Ruler.origin,Ruler.origin,Ivy.word,←show (↑j.toNat:Int)=j by omega]
    have v := h.2.1 j.toNat (by omega)
    rw [Int.zero_add] at v
    rw [v]
    exact faceCalm ⟨j.toNat,by omega⟩
  | succ t ih =>
    intro j l u
    have e (q : Int) (p : 0≤q) (v : q<428) : Ruler.frame x t q=Ruler.frame (Ivy.word calm) t q := by
      by_cases g : q<426
      · exact ih (by omega) _ p g
      have m := timing i
      let r := (q-426).toNat
      have z := stock ⟨t,by omega⟩ ⟨r,by unfold r;omega⟩
      dsimp only at z
      rw [h.1.1 t (by omega) _ (by omega) v,show q=↑(426+r:Nat) by unfold r;omega,Ivy.ideal,z]
      congr 1;omega
    rw [Ruler.add,Ruler.add (Ivy.word calm),Rotor.tick,Rotor.tick,
      e _ (by omega) (by omega),e _ (by omega) (by omega),e _ (by omega) (by omega)]

theorem Set.waited (h : Set x i) :
    Has (Ruler.frame x (wait (label i))) 0 (426+Holly.Home.size (label i)) (code i) := by
  have g : Has (Ruler.frame x (wait (label i))) 0 426 (evolve calm (wait (label i))) := by
    intro k l
    rw [h.pre (Nat.le_refl _) _ (by omega) (by omega),Int.zero_add,Ivy.ideal]
  apply g.append
  rw [show (0:Int)+↑(426:Nat)=426 by decide]
  exact fun k l => (h.1.2 k l).symm

theorem Set.started (h : Set x i) :
    Has (Ruler.frame x (delay i)) 0 (span i) (jam i) := by
  by_cases a : label i=0
  · have v := h.waited
    rw [a,show wait 0=0 by rfl,Ruler.origin] at v
    rw [delay,if_pos a,span,if_pos a]
    exact (first v a (h.2.2 a)).1
  obtain ⟨d,s,g⟩ := fits i a
  rw [d]
  exact h.waited.replace (Nat.le_of_eq s) g

end Rule30.Penta.Toll.East
