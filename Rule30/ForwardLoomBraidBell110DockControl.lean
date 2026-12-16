import Rule30.ForwardLoomBraidBell110DockFence

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Cert
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Routing (Op)
open Routing.Op (LeftEq readied)
open Packet (Has agree evolve)
open Plan.Packed (join)

/-! The guard of each operation makes the low part of the
evolved word independent of the east. The next low part and
the installed command uniquely identify the previous word. -/
variable {x y : Row} {i n w z u r : Nat} {o : Op}

theorem probeAt (h : probe i z u n=true) (g : n≤i) (l : r<n) :
    u.testBit r=(evolve z r).testBit (i-r) := by
  induction n generalizing i z u r with
  | zero => omega
  | succ n ih =>
    rw [probe,Bool.and_eq_true,beq_iff_eq] at h
    cases r with
    | zero => exact h.1.symm
    | succ r =>
      have a := ih h.2 (r:=r) (by omega) (by omega)
      rw [Nat.testBit_shiftRight,Nat.add_comm 1,show i-1-r=i-(r+1) by omega] at a
      exact a

theorem measured (h : probe i z u n=true) (g : n≤i) (b : i+n≤w)
    (raw : Has x (-↑w) w z) (l : r<n) : u.testBit r=run x r (-↑w+i) := by
  have a := raw.after r (m:=i-r+1) (by omega) (i-r) (by omega)
  rw [show -(w:Int)+↑r+↑(i-r:Nat)= -↑w+i by omega] at a
  exact (probeAt h g l).trans a

theorem prefixBack (c : o.Safe) (a : o.Present x) (l : o.width≤w)
    (k : agree o.width (z>>>(w-o.width)) o.bits=true)
    (e : Has (o.turn x) (-↑(w-o.width:Nat)) (w-o.width) (evolve z o.ticks)) :
    Has x (-↑w) w z := by
  let v : Row := fun j => z.testBit (j+w).toNat
  have raw (m : Nat) : Has v (-↑w) m z := by
    intro j _
    rw [show v (-↑w+j)=z.testBit (-↑w+↑j+↑w:Int).toNat from rfl,
      show (-(w:Int)+↑j+↑w).toNat=j by omega]
  have q : o.Present v := by
    have u : Has v (-↑o.width) o.width (z>>>(w-o.width)) := by
      intro j _
      rw [Nat.testBit_shiftRight]
      exact (raw (w+j+1) (w-o.width+j) (by omega)).trans (by
        congr 1
        omega)
    exact u.replace (by omega) k
  have b := (raw (w+2*o.ticks)).after o.ticks (m:=w-o.width) (by omega)
  have a0 := Routing.Op.recover c a q (n:=w-o.width) (by
    intro j l u
    let s := (j+w-o.width).toNat
    have h := e s (by unfold s;omega)
    have t := b s (by unfold s;omega)
    rw [show -↑(w-o.width:Nat)+(s:Int)=j by unfold s;omega] at h
    rw [show -(w:Int)+↑o.ticks+↑s=j+o.ticks-o.width by unfold s;omega] at t
    exact h.symm.trans t)
  intro j g
  exact (raw w j g).trans (a0 _ (by omega) (by omega)).symm

theorem throughTurn (o : Op) (x : Row) (r : Nat) (j : Int) :
    run (o.turn x) r j=run x (o.ticks+r) (j+o.ticks-o.width) := by
  have e : o.turn x=view (run x o.ticks) (↑o.ticks-o.width) := by
    funext i
    rw [Op.turn,view]
    congr 1
    omega
  rw [e,view_run,view,←run_add]
  congr 1
  omega

theorem checked {ops : List Op} (safe : Safe ops)
    (h : check ops w i z u=true) (l : LeftEq x (control ops y))
    (a : Has y (-60) 60 finish) :
    Has x (-↑w) w z ∧ ∀r : Nat,r<i → u.testBit r=run x r (-↑w+i) := by
  induction ops generalizing x w i z u with
  | nil =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨rfl,rfl⟩,b⟩ := h
    have q := a.replace (m:=60) (b:=z) (by decide) (by
      rw [agree] at b ⊢
      exact beq_iff_eq.mpr (beq_iff_eq.mp b).symm)
    refine ⟨?_,by intro;omega⟩
    intro j g
    exact (q j g).trans (l _ (by omega)).symm
  | cons o os ih =>
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨g,p,m⟩,code⟩,scan⟩,rest⟩ := h
    have c := safe o (by simp)
    obtain ⟨cmd,remain⟩ := readied c (y:=control os y) l
    have q := ih (fun v z => safe v (by simp [z])) rest remain
    have start := prefixBack c cmd g code q.1
    refine ⟨start,?_⟩
    intro r t
    by_cases f : r<o.ticks
    · exact measured scan p m start f
    have v := q.2 (r-o.ticks) (by omega)
    rw [Nat.testBit_shiftRight,throughTurn,show o.ticks+(r-o.ticks)=r by omega,
      show -↑(w-o.width:Nat)+↑(i-o.ticks:Nat)+(o.ticks:Int)-↑o.width= -↑w+i by omega] at v
    exact v

end Rule30.ForwardLoom.Braid.Bell110Dock.Cert
