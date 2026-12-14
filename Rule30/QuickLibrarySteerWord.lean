import Rule30.QuickLibrarySteerMotor

/-!
Eleven ticks update a whole growing word and advance the moving
reader by one site. The word itself chooses whether to do another
pass or start the return trip.
-/
namespace Rule30.Quick.Seven.Library.Steer.Motor
open Packet Plan.Packed

def advance (w : Nat) := evolve (join 1 10 0x2a9 w) 11

def trigger (w : Nat) :=
  decide (w%32=19 ∨ w%64=37 ∨ w%128=69)

/-- The right half-line is exact, with zeros above a finite word. -/
def Above (x : Row) (j : Int) (w : Nat) :=
  ∀ i : Nat, x (j+↑i)=w.testBit i

structure Ready (x : Row) (j : Int) (w : Nat) : Prop where
  head : Front x j 30 cruise
  data : Above x (j+30) w

variable {x : Row} {j : Int} {w : Nat}

theorem Above.after (h : Above x j w) (t : Nat) :
    Above (run x t) (j+↑t) (evolve w t) := by
  induction t generalizing x j w with
  | zero => simpa [run,evolve]
  | succ t ih =>
    have next : Above (step x) (j+1) (update 1 w) := by
      intro i
      have e := update_bit (L:=1) (i:=i) (j:=0) w
      simp only [bit,Nat.one_mul,Nat.add_zero] at e
      rw [e,step,←h,←h,←h]
      congr 2 <;> omega
    rw [evolve,show t+1=1+t by omega,run_add,show j+↑(1+t:Nat)=j+1+↑t by omega]
    exact ih next

theorem Above.prepend {n a : Nat} (h : Has x j n a) (b : Above x (j+n) w) :
    Above x j (join 1 n a w) := by
  intro i
  by_cases small : i<n
  · simpa [bit,h i small] using
      (join_left (L:=1) (x:=a) (y:=w) (j:=0) (by decide) small).symm
  have e := b (i-n)
  rw [show j+↑n+↑(i-n)=j+↑i by omega] at e
  rw [e]
  simpa [bit] using
    (join_right (L:=1) (x:=a) (y:=w) (i:=i) (n:=n) (j:=0) (by omega)).symm

private theorem crop (h : Ready x j w) {start len v : Nat} (eq : start+len=30)
    (table : ∀ k : Fin len, v.testBit k.val=cruise.testBit (start+k.val)) :
    Has x (j+↑start) len v := by
  intro k hk
  rw [table ⟨k,hk⟩,h.head.word _ (by omega)]
  dsimp only
  congr 1
  omega

theorem Ready.grows (h : Ready x j w) :
    Above (run x 11) (j+1+30) (advance w) := by
  have p : Has x (j+↑(20:Nat)) 10 0x2a9 :=
    crop h (by decide) (by decide)
  have q : Above x (j+↑(20:Nat)+↑(10:Nat)) w := by
    rw [show j+↑(20:Nat)+↑(10:Nat)=j+30 by omega]
    exact h.data
  rw [show j+1+30=j+↑(20:Nat)+↑(11:Nat) by omega]
  exact (Above.prepend p q).after 11

set_option maxHeartbeats 3000000 in
private theorem trigger_table : ∀ i : Fin 512,
    (evolve (join 1 14 0x2a9c i.val) 11).testBit 0=trigger i.val := by
  decide +kernel

/-- The comparison is performed by a particular physical site. -/
theorem Ready.decision (h : Ready x j w) :
    run x 11 (j+27)=trigger w := by
  have p : Has x (j+↑(16:Nat)) 14 0x2a9c :=
    crop h (by decide) (by decide)
  have q : Has x (j+↑(16:Nat)+↑(14:Nat)) 9 (w%512) := by
    intro i hi
    rw [show j+↑(16:Nat)+↑(14:Nat)=j+30 by omega,h.data,show (512:Nat)=2^9 by decide,
      Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  have e := ((p.append q).after (m:=1) 11 (by decide)) 0 (by decide)
  have pass : trigger (w%512)=trigger w := by
    unfold trigger
    exact decide_eq_decide.mpr (by omega)
  rw [trigger_table ⟨w%512,by omega⟩,pass,
    show j+↑(16:Nat)+↑(11:Nat)+↑(0:Nat)=j+27 by omega] at e
  exact e.symm

set_option maxRecDepth 20000 in
private theorem branch : test 30 cruise 30 [cruise,brake]=true := by decide +kernel

theorem Ready.chosen (h : Ready x j w) :
    Front (run x 11) (j+1) 30 (if trigger w then brake else cruise) := by
  obtain ⟨a,mem,z⟩ := h.head.goes branch
  have bit := z.word 26 (by decide)
  rw [show j+1+↑(26:Nat)=j+27 by omega,h.decision] at bit
  rw [←bit]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact z
  · exact z

theorem Ready.next (h : Ready x j w) (off : trigger w=false) :
    Ready (run x 11) (j+1) (advance w) := by
  have z := h.chosen
  rw [off] at z
  exact ⟨z,h.grows⟩

theorem Ready.turn (h : Ready x j w) (on : trigger w=true) :
    Present (run x 142) (j-12) false ∨ Present (run x 153) (j-11) false := by
  have z := h.chosen
  rw [on] at z
  have q := reverse z
  rw [←run_add,←run_add,show j+1-13=j-12 by omega,show j+1-12=j-11 by omega] at q
  exact q

def seed (j : Int) (w : Nat) : Row := fun i =>
  if i<j then wall j i else (join 1 30 cruise w).testBit (i-j).toNat

theorem prepared (j : Int) (w : Nat) : Ready (seed j w) j w := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [seed,if_pos hi]
  · intro k hk
    rw [seed,if_neg (by omega),show (j+↑k-j).toNat=k by omega]
    simpa [bit] using
      (join_left (L:=1) (x:=cruise) (y:=w) (j:=0) (by decide) hk).symm
  intro k
  rw [seed,if_neg (by omega),show (j+30+↑k-j).toNat=30+k by omega]
  simpa [bit,show 30+k-30=k by omega] using
    (join_right (L:=1) (x:=cruise) (y:=w) (i:=30+k) (n:=30) (j:=0) (by omega))

theorem Ready.whole (h : Ready x j w) : x=seed j w := by
  funext i
  by_cases e : i<j
  · rw [h.head.rail _ e,seed,if_pos e]
  have hi : Above x (j+↑(30:Nat)) w := h.data
  have eq := Above.prepend h.head.word hi (i-j).toNat
  rw [show j+↑(i-j).toNat=i by omega] at eq
  rwa [seed,if_neg e]

end Rule30.Quick.Seven.Library.Steer.Motor
