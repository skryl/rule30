import Rule30.SuccinctWestProfilesCheck

/-! A complete list of the rigidly translating profiles at the
WestEight velocity, including every spatial phase. -/
namespace Rule30.Succinct.West.Wave
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {x y : Row} {o : Int}

/-- Matching sixteen cells fixes every earlier cell. -/
theorem west_equal (d : Drifts x) (e : Drifts y)
    (h : ∀i : Nat,i<16 → x (o+↑i)=y (o+↑i)) (p : Int) (l : p≤o) : x p=y p := by
  have v := initial x o
  have u : Window y o (states 0) (word x o 16) := fun i a => (v i a).trans (h i a)
  have a : word x o 16<side := pack_lt _ _
  have b := shift d v a (o-p).toNat 0 (by decide)
  have c := shift e u a (o-p).toNat 0 (by decide)
  rw [show o-↑(o-p).toNat+↑(0:Nat)=p by omega] at b c
  exact b.symm.trans c

theorem multiple {p : Int} (u : Periodic x p) (i : Int) (n : Nat) :
    x i=x (i-p*↑n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    exact ih.trans (by
      rw [Int.natCast_succ,Int.mul_add,Int.mul_one,←Int.sub_sub]
      exact u _)

theorem common (d : Drifts x) : Periodic x 4355 := by
  intro i
  rcases periods d with u|u
  · exact multiple u i 67
  exact multiple u i 65

theorem rigid (d : Drifts x) (e : Drifts y)
    (h : ∀i : Nat,i<16 → x (o+↑i)=y (o+↑i)) : x=y := by
  funext i
  let n := (i-o).toNat
  rw [multiple (common d) i n,multiple (common e) i n]
  exact west_equal d e h _ (by unfold n;omega)

theorem classify_row (d : Drifts x) : ∃q : Fin 205,x=member q.val := by
  have l : word x 33 16<side := pack_lt _ _
  obtain ⟨m,b,h⟩ := covers l
  have v := shift d (initial x 33) l 33
  rw [show (33:Int)-↑(33:Nat)=0 by omega] at v
  exact ⟨⟨m,b⟩,rigid d (member_drifts m) (o:=0)
    fun i a => (v i a).symm.trans (h i a)⟩

theorem exact_list (x : Row) :
    Drifts x ↔ ∃q : Fin 205,x=member q.val ∧
      ∀r : Fin 205,x=member r.val → r=q := by
  constructor
  · intro h
    obtain ⟨q,e⟩ := classify_row h
    exact ⟨q,e,fun _ u => distinct (u.symm.trans e)⟩
  rintro ⟨q,rfl,_⟩
  exact member_drifts _

end Rule30.Succinct.West.Wave
