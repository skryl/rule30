import Rule30.MotorRouteTable

/-! At each reset the entire physical row is ready for the next test.
The remaining payload encodes the original data, including the free
suffix. A separate comparison changes just one site after tick 88. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route

def launch (a b x y : Bool) (u : Nat) := start 19 (input a b x y u)
def checkpoint (a b x y e : Bool) (u : Nat) :=
  flipAt e 150 (run (launch a b x y u) 88)

theorem ordinary (a b x y : Bool) (u : Nat) :
    checkpoint a b x y false u=run (launch a b x y u) 88 :=
  unchanged _ _

theorem inputs (a b x y : Bool) (u : Nat) :
    let row := launch a b x y u
    row 170=a ∧ row 172=b ∧ row 192=x ∧ row 221=y := by
  obtain ⟨p,q,r,s⟩ := literal_bits a b x y u
  exact ⟨(literal 19 _ 59).trans p,(literal 19 _ 61).trans q,
    (literal 19 _ 81).trans r,(literal 19 _ 110).trans s⟩

theorem write (a b x y : Bool) (u : Nat) :
    run (launch a b x y u) 88 150=nand a b :=
  (contents (j:=19) (by decide) (first a b x y u) 31).trans (fourth a b x y u)

theorem edit_cell (j : Int) (x i : Nat) (e : Bool) :
    flipAt e (j+92+↑i) (start j x)=start j (change e i x) := by
  rw [start,start,show j+92+↑i=j+30+↑(62+i:Nat) by omega,flipped]
  apply congrArg (seed j)
  cases e
  · rfl
  simp only [change,↓reduceIte]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<62
  · have h : load x%2^62=load (x ^^^ 2^i)%2^62 := by unfold load;omega
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (show ¬62+i=k by omega),
        Bool.xor_false,mod_bits h hk]
  obtain ⟨r,rfl⟩ : ∃ r, k=62+r := ⟨k-62,by omega⟩
  rw [Nat.testBit_xor,Nat.testBit_two_pow,load_high,load_high,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem saved (a b x y e : Bool) (u : Nat) :
    checkpoint a b x y e u=start 27 (stored a b x y e u) := by
  have p : run (launch a b x y u) 88=start 27 (state (input a b x y u) 4) :=
    (orbit (j:=19) (by decide) (first a b x y u)).1
  rw [checkpoint,p,show (150:Int)=27+92+↑(31:Nat) by decide,edit_cell]
  rfl

theorem restore (a b x y e : Bool) (u k : Nat) (h : k≤extra a b e) :
    run (checkpoint a b x y e u) (22*k)=
      start (27+2*↑k) (state (stored a b x y e u) k) := by
  have pre : runs (stored a b x y e u) k :=
    fun i hi => (further a b x y e u).1 i (by omega)
  rw [saved]
  exact (orbit (j:=27) (by decide) pre).1

theorem first_failure (a b x y e : Bool) (u : Nat) :
    let n := extra a b e
    ¬∃ v, run (checkpoint a b x y e u) (22*n+22)=start (27+2*↑n+2) v := by
  dsimp only
  rw [run_add,restore _ _ _ _ _ _ _ (Nat.le_refl _),cycle_iff,(further a b x y e u).2]
  decide

/-- The address and both candidates, in literal cells on the same row.
All positions on this row are measured from the original launch. -/
theorem registers (a b x y e : Bool) (u : Nat) :
    let row := run (checkpoint a b x y e u) 88
    row 128=((a && b) ^^ e) ∧ row 353=x ∧ row 351=y := by
  have r := restore a b x y e u 4 (by unfold extra;split <;> decide)
  dsimp only
  rw [show (88:Nat)=22*4 by decide,r]
  obtain ⟨p,q,s⟩ := eighth a b x y e u
  exact ⟨(literal 35 _ 1).trans p,(literal 35 _ 226).trans q,(literal 35 _ 224).trans s⟩

theorem gate (a b x y e : Bool) (u : Nat) :
    (∃ v, run (checkpoint a b x y e u) 110=start 37 v) ↔
      run (checkpoint a b x y e u) 88 128=true := by
  rw [(registers a b x y e u).1,show (110:Nat)=22*4+22 by decide,run_add,
    restore a b x y e u 4 (by unfold extra;split <;> decide)]
  change (∃ v, run (start 35 _) 22=start (35+2) v) ↔ _
  rw [cycle_iff,ninth]

set_option exponentiation.threshold 512

/-- The suffix is literal, beginning at site 531. -/
theorem suffix (a b x y : Bool) (u i : Nat) :
    launch a b x y u (531+↑i)=u.testBit i := by
  have high : input a b x y u >>> 420=u := by
    rw [Nat.shiftRight_eq_div_pow,input]
    have p := Bool.toNat_le a
    have q := Bool.toNat_le b
    have r := Bool.toNat_le x
    have s := Bool.toNat_le y
    omega
  rw [launch,show 531+↑i=(19:Int)+92+↑(420+i:Nat) by omega,literal,
    ←Nat.testBit_shiftRight,high]

/-- The same Boolean function is already visible on the first pass. -/
theorem first_nand (a b x y : Bool) (u : Nat) :
    run (launch a b x y u) 11 179=nand a b := by
  have low : middle (input a b x y u)%2^130=middle (input a b x y 0)%2^130 := by
    apply advance_congr
    have h := Triple.low 80 (by decide) (input_low a b x y u)
    unfold load
    omega
  rw [launch,phase,show (179:Int)=19+1+30+↑(129:Nat) by decide,(prepared _ _).data,
    mod_bits low (show 129<130 by decide)]
  cases a <;> cases b <;> cases x <;> cases y <;> decide +kernel

/-- A second, independent diagnostic changes just the address cell at
the eighth reset. It reverses the ninth test on all sixteen inputs. -/
theorem address_edit (a b x y d : Bool) (u : Nat) :
    (∃ v, run (flipAt d 128 (run (launch a b x y u) 176)) 22=start 37 v) ↔
      ((a && b) ^^ d)=true := by
  have q : run (launch a b x y u) 176=start 35 (state (stored a b x y false u) 4) := by
    have h := restore a b x y false u 4 (by unfold extra;split <;> decide)
    rw [ordinary,←run_add] at h
    exact h
  rw [q,show (128:Int)=35+92+↑(1:Nat) by decide,edit_cell]
  change (∃ v, run (start 35 _) 22=start (35+2) v) ↔ _
  have lo := state_low (n:=228) 4 (stored_low a b x y false u)
  rw [cycle_iff,enabled_low (mod_change (Triple.low 12 (by decide) lo) d 1)]
  cases a <;> cases b <;> cases x <;> cases y <;> cases d <;> decide +kernel

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Route
