import Rule30.WatchHeadLiftWrite

/-!
A seven-site alarm, 1100110 in increasing spatial order. It is absent
everywhere on each inactive input. A positive input first displays it
at tick twelve. Later copies are transported away from the command.
-/
namespace Rule30.HeadLift
open Packet Plan.Packed Ruler
open HeadFuse (Pair mask)

def alarm : Cook.Marker :=
  ⟨.space,[true,true,false,false,true,true,false],by decide⟩

theorem present (x : Row) (t : Nat) (j : Int) :
    alarm.present x t j ↔ Has (frame x t) (j-↑t) 7 51 := by
  have eq : alarm.word=List.ofFn fun i : Fin 7 => (51:Nat).testBit i.val := by decide +kernel
  rw [alarm,Cook.Marker.space]
  have e : [true,true,false,false,true,true,false]=
      List.ofFn fun i : Fin 7 => (51:Nat).testBit i.val := eq
  rw [e]
  constructor
  · intro h k l
    have g := h ⟨k,by simp [l]⟩
    simpa only [List.get_eq_getElem,List.getElem_ofFn,frame,show j-↑t+↑k+↑t=j+↑k by omega]
      using g.symm
  intro h k
  have g := h k.val (by simpa using k.isLt)
  simpa only [List.get_eq_getElem,List.getElem_ofFn,frame,show j-↑t+↑k.val+↑t=j+↑k.val by omega]
    using g.symm

theorem absent {x : Row} {n a u : Nat} {j p : Int} (h : Has x j n a)
    (l : j≤p) (m : p<j+↑u) (f : u≤240) (r : u+6≤n)
    (ok : (mask 51 a 7 &&& ones u)=0) : ¬Has x p 7 51 := by
  intro e
  let d := (p-j).toNat
  have small : d<u := by unfold d;omega
  have b := HeadFuse.matched 51 a 7 d (by omega) fun k g => by
    rw [h _ (by omega),e _ g,show j+↑(d+k:Nat)=p+↑k by unfold d;omega]
  have c := congrArg (fun v : Nat => v.testBit d) ok
  simp [Nat.testBit_and,small,b] at c

theorem regularTime (b : Pair) (h : b.high=false) (t : Nat) :
    frame (input b) t=frame (input b) (t%15) := by
  funext j
  by_cases g : cut 0≤j
  · rw [sourceUpper _ _ _ g,sourceUpper _ _ _ g]
    let p := HeadFuse.load (HeadFuse.tape [b])
    have eq : ∀ i,(p i).high=false := by
      intro i
      by_cases a : i<0
      · exact HeadFuse.lower _ _ a
      by_cases e : i=0
      · rw [e];exact h
      unfold p
      rw [HeadFuse.load,if_neg a,HeadFuse.last _ _ (by simp;omega)]
      rfl
    simpa only [Nat.div_add_mod] using
      HeadFuse.stretch (x:=HeadFuse.row p) (j:=cut 0) (m:=15)
        (fun k _ => congrFun (HeadFuse.returns _ eq) k) (t/15) (t%15) j g
  let i := ((-58-j)/30).toNat
  let k := (j-cut (i+1)).toNat
  have m : k<30 := by unfold k i cut at *;omega
  have e : cut (i+1)+↑k=j := by unfold k i cut at *;omega
  have u := intact b i t (inactive b h _ _) k m
  have v := intact b i (t%15) (inactive b h _ _) k m
  rw [e] at u v
  rw [←u,←v,belt,belt,show (state (i+1)+t%15)%15=(state (i+1)+t)%15 by omega]

def chain (s : Nat) := join 1 30 (belt s) (line (s+1))

theorem chainOf (b : Pair) (i : Nat) :
    Has (input b) (cut (i+3)) 90 (chain (state (i+3))) := by
  have a := laidBelt b i
  rw [←cutStep (i+1)] at a
  have d := (laidBelt b (i+1)).append a
  rw [←cutStep (i+2)] at d
  rw [chain,line,stateStep (i+2),beltPeriod,
    show state (i+2)+15+1=state (i+2)+1+15 by omega,stateStep (i+1),beltPeriod,beltPeriod]
  exact (laidBelt b (i+2)).append d

set_option maxHeartbeats 2500000 in
theorem chainClear (s t : Fin 15) :
    (mask 51 (evolve (chain s.val) t.val) 7 &&& ones 30)=0 := by decide +revert +kernel

theorem chainMod (s : Nat) : chain (s%15)=chain s := by
  unfold chain line
  rw [beltMod,beltAdd,show s%15+1+1=s%15+2 by omega,beltAdd]

def socket (b : Pair) :=
  join 1 30 (belt (state 2)) (join 1 30 (belt (state 1)) (patch b))

theorem socketOf (b : Pair) : Has (input b) (cut 2) 304 (socket b) := by
  have w := firstBlock b
  rw [show cut 0=cut 1+↑(30:Nat) by decide] at w
  have v := (laidBelt b 0).append w
  rw [show cut (0+1)=cut 2+↑(30:Nat) by decide] at v
  exact (laidBelt b 1).append v

set_option maxHeartbeats 1500000 in
theorem socketClear (b : Pair) (t : Fin 15) (h : b.high=false ∨ t.val<12) :
    (mask 51 (evolve (socket b) t.val) 7 &&& ones 60)=0 := by
  cases b;decide +revert +kernel

set_option maxHeartbeats 1500000 in
theorem aboveClear (b : Pair) (t : Fin 15) (h : b.high=false ∨ t.val<12) :
    (mask 51 (evolve (HeadFuse.seed b) t.val) 7 &&& ones 240)=0 := by
  cases b;decide +revert +kernel

theorem unseen (b : Pair) (t : Nat) (l : t<15) (h : b.high=false ∨ t<12) (j : Int) :
    ¬Has (frame (input b) t) j 7 51 := by
  by_cases u : j<cut 2
  · let i := ((-118-j)/30).toNat
    have e := chainClear ⟨state (i+3)%15,by omega⟩ ⟨t,l⟩
    dsimp only at e
    rw [chainMod] at e
    exact absent (Quad.Glider.after (chainOf b i) t (m:=36) (by omega))
      (by unfold i cut at *;omega) (by unfold i cut at *;omega) (by decide) (by decide) e
  by_cases v : j<cut 0
  · exact absent (Quad.Glider.after (socketOf b) t (m:=66) (by omega))
      (by omega) (by unfold cut at *;omega) (by decide) (by decide) (socketClear b ⟨t,l⟩ h)
  let p := HeadFuse.load (HeadFuse.tape [b])
  let i := HeadFuse.slot j
  have a : (p i).high=false ∨ t<12 := by
    by_cases e : i<0
    · exact Or.inl (HeadFuse.lower _ _ e)
    rw [show i=0 by unfold i HeadFuse.slot cut at *;omega]
    exact h
  have m := HeadFuse.split j
  have z := HeadFuse.indexBound j
  have top := absent (Quad.Glider.after (HeadFuse.cone p i) t (m:=246) (by omega))
    (p:=j) (by unfold i;omega) (by unfold i;omega) (by decide) (by decide) (aboveClear _ ⟨t,l⟩ a)
  intro g
  apply top
  intro k d
  rw [g k d]
  exact sourceUpper b t _ (by omega)

theorem silence (b : Pair) (h : b.high=false) (t : Nat) (j : Int) :
    ¬alarm.present (input b) t j := by
  rw [present,regularTime b h]
  exact unseen _ _ (by omega) (Or.inl h) _

theorem firstHit (b : Pair) (h : b.high=true) :
    alarm.present (input b) 12 (-13) ∧
    ∀ t<12,∀ j,¬alarm.present (input b) t j := by
  have e : b=trigger := by cases b;decide +revert +kernel
  constructor
  · rw [e,present]
    have q := Quad.Glider.after loaded 12 (m:=280) (by decide)
    have m : Has (frame (input trigger) 12) (-13-↑(12:Nat)) 7 (evolve lead 12 >>> 92) := by
      intro k l
      rw [Nat.testBit_shiftRight,q _ (by omega),
        show cut 2+↑(92+k:Nat)= -13-↑(12:Nat)+↑k by unfold cut;omega]
    exact m.replace (Nat.le_refl _) (by decide +kernel)
  intro t l j
  rw [present]
  exact unseen _ _ (by omega) (Or.inr l) _

theorem somewhere (b : Pair) : alarm.eventually (input b) ↔ b.high=true := by
  constructor
  · rintro ⟨t,j,h⟩
    cases a : b.high with
    | true => rfl
    | false => exact False.elim (silence b a t j h)
  intro h
  exact ⟨_,_,(firstHit b h).1⟩

end Rule30.HeadLift
