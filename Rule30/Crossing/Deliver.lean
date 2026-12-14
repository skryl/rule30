import Rule30.Crossing.Transfer

/-!
Each delivery leaves the full controller ready to continue.
The period of the initial left background and its phase are common
to all four inputs. Only two individual cells carry input data.
-/
namespace Rule30.PhaseReader.Memory.Route.Transfer
open Packet Plan.Packed Routing Strip
open Cycle (Phase Mark Ready Recorded field)

variable {x y : Row} {u v : Bool}

private theorem step {n w m z t : Nat} {bs : List Bool}
    (h : Has x (-36) n w) (s : Same x y (-36+n))
    (time : elapsed bs = t) (ok : check m z n w bs = true) :
    Has (front x t) (-36) m z ∧ Same (front x t) (front y t) (-36+m) := by
  have p : Has y (-36) n w := by
    intro i hi
    rw [← s _ (by omega)]
    exact h _ hi
  obtain ⟨a,b⟩ := sound h ok
  have c := (sound p ok).1
  rw [time] at a b c
  refine ⟨a,?_⟩
  intro i hi
  by_cases e : i < -36
  · exact b _ s i e
  have q := (a (i+36).toNat (by omega)).symm.trans (c _ (by omega))
  rwa [show -(36:Int)+↑(i+36).toNat=i by omega] at q

private theorem unchanged {i j : Int} (s : Same x y i) (le : i ≤ j) (b : Bool) :
    Same x (change y j b) i := by
  intro k hi
  simp [change,show k ≠ j by omega,s k hi]

private def tail : List Bool := [false,true,true,true,true,true,true,false]

theorem protected_result (h : loader.Present x) (a b c : Bool) :
    Same (loader.turn x) (last x a b c) 0 := by
  obtain ⟨p,q⟩ := step (n:=36) (m:=29) (z:=0x14c6aa77) (t:=5) h
    (y:=x) (fun _ _ => rfl) (bs:=[false,true,false]) (by decide) (by decide +kernel)
  obtain ⟨p',q'⟩ := step (m:=26) (z:=0x37d55a1) (t:=3) p
    (unchanged (j:=8) q (by decide) a) (bs:=[true]) (by decide) (by decide +kernel)
  obtain ⟨p'',q''⟩ := step (m:=23) (z:=0x1aaa1c) (t:=3) p'
    (unchanged (j:=4) q' (by decide) b) (bs:=[true]) (by decide) (by decide +kernel)
  have eq := (step (m:=0) (z:=0) (t:=20) p''
    (unchanged (j:=0) q'' (by decide) c) (bs:=tail) (by decide) (by decide +kernel)).2
  intro i hi
  rw [Connect.turn_eq,last,atSite,atSite]
  simp only [← combine] at eq
  exact eq (-36+i) (by omega)

theorem safe : Protected loader :=
  protects (bs:=[true,true,true,true,true,true,true,true,true,true,false])
    (by decide) (by decide +kernel)

private theorem longer (m n : Nat) (le : n ≤ m) :
    Op.Pins (loader.fill field m) (loader.width+n) (loader.fill field n) := by
  intro i lo hi
  induction m with
  | zero =>
    have z : n=0 := by omega
    subst n;rfl
  | succ m prev =>
    by_cases eq : m+1=n
    · rw [eq]
    rw [Op.fill]
    dsimp only
    rw [if_neg (by omega)]
    exact prev (by omega)

def seed (u v : Bool) : Row := fun i =>
  if i<0 then loader.fill field (-i).toNat i
  else (raw u v).testBit i.toNat

theorem direct (u v : Bool) :
    seed u v 0 = u ∧ seed u v 8 = v ∧
    (∀ i : Int, i ≠ 0 → i ≠ 8 → seed u v i = seed false false i) ∧
    (∀ i : Int, 20 < i → seed u v i = false) := by
  have blank (u v : Bool) (i : Int) (hi : 20 < i) : seed u v i = false := by
    rw [seed,if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show raw u v < 2^21 by cases u <;> cases v <;> decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨by cases u <;> cases v <;> decide, by cases u <;> cases v <;> decide,?_,blank u v⟩
  intro i ne nx
  by_cases gt : 20 < i
  · rw [blank _ _ _ gt,blank _ _ _ gt]
  rw [seed,seed]
  split
  · rfl
  have tab : ∀ a b : Bool, ∀ j : Fin 21, j.val ≠ 0 → j.val ≠ 8 →
      (raw a b).testBit j.val = (raw false false).testBit j.val := by decide +kernel
  exact tab u v ⟨i.toNat,by omega⟩ (by dsimp;omega) (by dsimp;omega)

theorem loaded (u v : Bool) :
    Start (seed u v) u v ∧ Same (loader.turn (seed u v)) field 0 := by
  have use (n : Nat) : Op.Pins (seed u v) (loader.width+n) (loader.fill field n) := by
    intro i lo hi
    rw [seed,if_pos hi]
    by_cases e : n ≤ (-i).toNat
    · exact longer _ _ e _ lo hi
    exact (longer n (-i).toNat (by omega) i (by omega) hi).symm
  refine ⟨⟨(advance safe (use 0)).1,?_⟩,?_⟩
  · intro i _
    rw [seed,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]
  intro i hi
  exact (advance safe (use (-i).toNat)).2 _ (by omega) hi

theorem deliver (u v a b c : Bool) :
    Ready (last (seed u v) a b c) (mark (select u v a b c)) := by
  obtain ⟨h,p⟩ := loaded u v
  exact ⟨fun i hi => (protected_result h.1 a b c i hi).symm.trans (p i hi),arrive h a b c⟩

theorem ordinary (x : Row) : last x false false false = loader.turn x := by
  have eq (z : Row) (j : Int) : change z j false = z := by funext i;simp [change]
  rw [last,third,second,first,eq,eq,eq,← combine,← combine,← combine,Connect.turn_eq]
  rfl

theorem automatic (u v : Bool) :
    Ready (atSite (front (seed u v) 31) (-36)) (mark (u || v)) := by
  have p := deliver u v false false false
  rw [ordinary,Connect.turn_eq,show select u v false false false=(u||v) by simp [select]] at p
  exact p

theorem back (u v a b c : Bool) (k : Nat) :
    let y := last (seed u v) a b c
    let q := mark (select u v a b c)
    Recorded (Cycle.write (Cycle.stride y (3*k+(Cycle.gap q-1)))) true false :=
  (deliver u v a b c).bank k

theorem cycle (u v : Bool) : Tail.Return (atSite (seed u v) (-36)) 31 67 52 := by
  intro i hi
  have p := automatic u v
  have eq := (p.next.1 i hi).trans (p.1 i hi).symm
  rw [Connect.turn_eq,Connect.local_eq,← combine,atSite,atSite,atSite,
    show -(Cycle.block.width:Int)+i = i-↑(52:Nat) by change -(52:Int)+_=_;omega] at eq
  rw [Connect.local_eq,Connect.local_eq,atSite,atSite]
  exact eq

theorem fixed_tails :
    ∃ start period : Nat, 0 < period ∧ start + period ≤ 88+2^134 ∧
      ∀ u v : Bool,
        (∀ i : Int, i ≤ -(start:Int) →
          seed u v (i-period) = seed u v i ∧ seed u v i = seed false false i) ∧
        (∀ i : Int, 20 < i → seed u v i = false) := by
  obtain ⟨a,b,lt,le,eq⟩ := Tail.periodic (cycle false false) (by decide)
  change b ≤ 2^134 at le
  refine ⟨88+a,b-a,by omega,by omega,fun u v => ⟨?_,(direct u v).2.2.2⟩⟩
  intro i lo
  have first := (direct u v).2.2.1 i (by omega) (by omega)
  refine ⟨?_,first⟩
  rw [(direct u v).2.2.1 (i-↑(b-a)) (by omega) (by omega),first]
  have p := eq (-88-(a:Int)-i).toNat
  rw [atSite,atSite,
    show -36+(-(↑(52:Nat):Int)-a-↑(-88-(a:Int)-i).toNat)=i by omega,
    show -36+(-(↑(52:Nat):Int)-b-↑(-88-(a:Int)-i).toNat)=i-↑(b-a) by omega] at p
  exact p.symm

end Rule30.PhaseReader.Memory.Route.Transfer
