import Rule30.Quad.WaveFeedback

/-! A single initial row supplies all inputs. The leading controller
writes its selector at tick 68. That literal write controls the next
carry location and the rate of a reusable two-cell memory. -/
namespace Rule30.Quad.Wave.Panel
open Ruler Packet Plan.Packed

def input (a : Bool) : Bits := ⟨true,true,!a,true⟩

def prepare (a : Bool) (r : Reg) : Reg :=
  let d := r.d ^^ a
  ⟨d,r.e ^^ !d,r.f ^^ (a || !d)⟩

def payload (a : Bool) (r : Reg) (w : List Bool) :=
  let v := prepare a r
  v.d::v.e::v.f::w

def initial (a : Bool) (r : Reg) (w : List Bool) := start (input a) (payload a r w)

def machine (a : Bool) (r : Reg) (w : List Bool) (p : List Tape.Request) :=
  (initial a r w).compile p

def head (a : Bool) := join 1 4 (input a).pack Mode.lead.raw

variable (a : Bool) (r : Reg) (w : List Bool) (p : List Tape.Request)

theorem initial_head (n : Nat) : Has (initial a r w).row (-1-3) n (head a) := by
  have g := Wave.packed (seed (input a) (payload a r w)) (-1)
  rw [seed_bits] at g
  have q : Has (seed (input a) (payload a r w)) (-1-3+↑(4:Nat)) n Mode.lead.raw :=
    seed_head _ _ _
  intro i hi
  exact g.append q i (by omega)

theorem initial_data : regs (initial a r w).row (-1)=prepare a r := by
  rw [regs]
  have e (i : Nat) (hi : i<3) :
      (initial a r w).row (-5-↑i)=(payload a r w)[i]'(by simp [payload];omega) :=
    seed_payload _ _ _ _
  rw [show (-1:Int)-4= -5-↑(0:Nat) by omega,
    show (-1:Int)-5= -5-↑(1:Nat) by omega,
    show (-1:Int)-6= -5-↑(2:Nat) by omega,e 0 (by decide),e 1 (by decide),e 2 (by decide)]
  rfl

theorem initial_write :
    let y := frame (initial a r w).row 68
    Armed y (-1) a ∧ regs y (-1)=r := by
  have top : evolve (head a) 68=code a true := by cases a <;> decide +kernel
  have val (v : Reg) : agree 3 (change (head a) (prepare a v) 68) v.pack=true := by
    obtain ⟨d,e,f⟩ := v
    cases a <;> cases d <;> cases e <;> cases f <;> decide +kernel
  refine ⟨fun n => ?_,calculate (initial_head a r w) ?_⟩
  · rw [←top];exact evolve_top (initial_head a r w) _ _
  rw [initial_data]
  exact val r

theorem written :
    let y := frame (machine a r w p).row 68
    Armed y (-1) a ∧ regs y (-1)=r := by
  have eq : ∀ k≥ -7,frame (machine a r w p).row 68 k=frame (initial a r w).row 68 k := by
    intro k hk
    exact (initial a r w).preserves p _ k (by simp only [initial,start,payload,List.length_cons];omega)
  have g := initial_write a r w
  refine ⟨Top.copy g.1 (fun k hk => eq k (by omega)),?_⟩
  dsimp only
  rw [regs,eq _ (by omega),eq _ (by omega),eq _ (by omega)]
  exact g.2

theorem address_used :
    let e := machine a r w p
    let x := e.row
    let y := frame x 68
    x (-3)=(!a) ∧ y (-3)=a ∧ e.tap 1=address (-1) (y (-3)) ∧
      e.tap (if y (-3) then 2 else 1)= -6 := by
  let e := machine a r w p
  have q : cells e.row (-1)=input a :=
    (Tape.combined (input a) (payload a r w) p).2.1
  have h := (written a r w p).1
  have v := congrArg Bits.a (Top.bits h)
  simp only [cells,show (-1:Int)-2= -3 by omega] at v
  have t : e.tap 1=address (-1) a := Rightmost.unique ((e.edge 1).shift 68) (first h)
  refine ⟨congrArg Bits.a q,v,?_,?_⟩
  · rw [v];exact t
  rw [v]
  have g := divider h
  have m : period (if a then 2 else 1)=pace a := by cases a <;> decide
  have j := (e.edge (if a then 2 else 1)).shift 68
  rw [m] at j
  exact Rightmost.unique j g

/-- Reuse at the leading panel, arbitrary requested reactions
deeper down, and unboundedly many further register precisions
all belong to this same finite patch. -/
theorem run_all (n d : Nat) :
    let e := machine a r w p
    let y := frame e.row (68+8192*n)
    Track e.row (-1) .lead 1024 ∧
    regs y (-1)=r ∧ Reaction y (-1) a ∧ Reaction (frame y 4096) (-1) a ∧
    regs (frame y 7940) (-1)=⟨r.d,r.e,r.f ^^ r.select a⟩ ∧
    regs (frame y 8192) (-1)=r ∧ e.Contains (initial a r w).next p ∧
    ∃ i,e.tap i< -(d:Int) ∧ d<period i ∧
      ∀ m, Track (frame e.row (e.sample i m)) (e.tap i) .far (period i) ∧
        Readout (frame e.row (e.sample i m)) (e.tap i) .far := by
  have u := Tape.combined (input a) (payload a r w) p
  have g := written a r w p
  have v := cycle g.1 n
  rw [g.2] at v
  dsimp only
  rw [add _ 68]
  exact ⟨u.1,v.1,v.2.1,v.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2,u.2.2.2,
    (machine a r w p).unbounded d⟩

end Rule30.Quad.Wave.Panel
