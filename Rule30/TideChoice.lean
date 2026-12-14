import Rule30.TideReport

/-!
A remote choice among three displacements. The first one across the
blank channel controls a NOR. If the leading bit is clear, an adjacent
cell makes an additional choice. No assumption is made about the
remaining word. All three options use identical initial preparation
apart from the two input bits themselves.
-/
namespace Rule30.Tide.Reader
variable (r : Reader) (b c : Bool) (w : List Bool)

theorem pair :
    (r.seed b (c::w)).x (r.address+1)=c := by
  have a := r.rest b (c::w) ⟨0,by simp⟩
  simpa using a

theorem second :
    run (r.seed false (c::w)).x r.time (r.site+3)=c := by
  by_cases h : r.time=0
  · rw [show r.site+3=r.address+1 by unfold address;omega,h,run,r.pair]
  let j := r.site+3-↑r.time
  have a : j+2*↑r.time=r.address+1 := by unfold j address;omega
  have big : (0:Int)<↑r.time := Int.ofNat_pos.mpr (Nat.pos_of_ne_zero h)
  have p : j≤r.address := by unfold j address;omega
  have f (i : Int) (l : j≤i) (u : i≤r.address) : (r.seed false (c::w)).x i=false := by
    by_cases d : i=r.address
    · rw [d,r.selectedBit]
    exact r.hole _ _ _ (by unfold j at l;unfold point;omega) (by omega)
  have e : ∀ i, j<i → i<j+2*↑r.time → (r.seed false (c::w)).x i=false :=
    fun i l u => f i (by omega) (by omega)
  have g := HeadBoundary.clear (by omega : 0<r.time) e
  rw [a,r.pair,show j+↑r.time=r.site+3 by unfold j;omega,f j (by omega) p] at g
  simpa using g

theorem adjacent :
    let s := r.seed b (c::w)
    run s.x (r.time+1) (r.site+1)=(!b) ∧
    run s.x (r.time+1) (r.site+2)=(b || c) := by
  refine ⟨r.arrive b _,?_⟩
  rw [run,step,show r.site+2-1=r.site+1 by omega,
    show r.site+2+1=r.site+3 by omega,r.silent _ _ _ (Nat.le_refl _),r.input]
  cases b
  · rw [r.second]
    simp [localRule]
  rfl

private theorem color (e : phase r.time r.site=8) :
    substrate (r.time+1) (r.site+2)=true ∧ substrate (r.time+1) (r.site+3)=false := by
  have h (k : Nat) :
      substrate (r.time+1) (r.site+↑k)=ink (8+41+10*k) := by
    rw [substrate,show phase (r.time+1) (r.site+↑k)=
      (phase r.time r.site+41+10*k)%42 by unfold phase;omega,e,reduced]
  rw [show r.site+2=r.site+↑(2:Nat) by omega,show r.site+3=r.site+↑(3:Nat) by omega,
    h 2,h 3]
  decide +kernel

def displacement (b c : Bool) : Int := if b then 1 else if c then 3 else 2

theorem choice (e : phase r.time r.site=8) :
    (r.seed b (c::w)).pos (r.time+1)=r.site+displacement b c := by
  cases b
  case true => exact (r.gate true (c::w)).2.2.2.2.2.2.mpr rfl
  let s := r.seed false (c::w)
  have d : s.width (r.time+1)<s.width r.time := (r.gate false (c::w)).2.2.2.2.2.1.mpr rfl
  have l : s.pos r.time=r.site := (r.gate false (c::w)).1
  unfold Board.width at d
  rw [l] at d
  have g := s.cut (r.time+1)
  have q : run s.x (r.time+1) (r.site+2)=c := (r.adjacent false c w).2
  obtain ⟨a,f⟩ := r.color e
  change s.pos (r.time+1)=_
  by_cases h : c=false
  · rw [h] at q ⊢
    change s.pos (r.time+1)=r.site+2
    by_cases z : r.site+2<s.pos (r.time+1)
    · have k := g.before _ z
      rw [q,a] at k
      contradiction
    omega
  have m : c=true := by cases c <;> simp_all
  rw [m] at q ⊢
  change s.pos (r.time+1)=r.site+3
  have p : s.pos (r.time+1)≠r.site+2 := by
    intro z
    exact g.different (by rw [z,q,a])
  by_cases z : r.site+3<s.pos (r.time+1)
  · have k := g.before _ z
    have b : run s.x r.time (r.site+2)=false := r.input false _
    have v : run s.x r.time (r.site+3)=true := (r.second _ _).trans m
    rw [f,run,step,show r.site+3-1=r.site+2 by omega,b,v] at k
    exact (Bool.false_ne_true k.symm).elim
  omega

end Rule30.Tide.Reader
