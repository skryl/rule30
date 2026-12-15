import Rule30.CanalAncestryTest

/-!
Five eastern cells force phase synchronization after a sharp sixteen
quiet ticks. Each five-bit field in the certificate bounds the possible
length of the quiet past, saturated at sixteen. For the transition test
the sixth eastern bit can be chosen afresh on *every* tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry

private def certificate : Nat → Nat
  | 0 => 0x08430019e478410019e2085e10180478410009e2
  | 1 => 0x3c005380031c0001000304005380001c00010003
  | 2 => 0x0842304088304030408408481040083040304088
  | 3 => 0x24121040a7240050152721521040072400501522
  | 4 => 0x3180880008318008000301808800003080080003
  | 5 => 0x0843000c904841001c870852100c104841001c87
  | 6 => 0x4401020008440001000804010200004400010008
  | 7 => 0x0842304129804030412908521040098040304129
  | 8 => 0x24141041502400a0295022941040102400a02942
  | 9 => 0x5ae01042055ac0b040655ae010400512c0b04065
  | 10 => 0x640c1040c364010030cc640c10400314010030cc
  | 11 => 0x6c0048000d6c0008000d0400480000688008000d
  | 12 => 0x084011800e094008000e0040e18000094008000e
  | _ => 0

def depth (p : Nat) (a b c d e : Bool) :=
  let z := prepend a (prepend b (prepend c (prepend d e.toNat)))
  (certificate (p%13) >>> (5*z)) &&& 31

set_option maxHeartbeats 4000000 in
private theorem advance : ∀ p : Fin 13, ∀ a b c d e f : Bool,
    (clock p.val=false → a=false) →
    min 16 (depth p.val a b c d e+1) ≤
      depth (p.val+1) (localRule (clock p.val) a b) (localRule a b c)
        (localRule b c d) (localRule c d e) (localRule d e f) := by decide +kernel

private theorem close : ∀ p : Fin 13, ∀ b c d e : Bool,
    clock p.val=false → 16≤depth p.val true b c d e →
      p.val=11 ∧ b=true ∧ c=false := by decide +kernel

def bound (x : Row) (i : Int) (p : Nat) :=
  depth p (x (i+1)) (x (i+2)) (x (i+3)) (x (i+4)) (x (i+5))

variable {x : Row} {i : Int} {t p : Nat}

theorem progress (l : Lower x i p) (s : ¬hit x i) :
    min 16 (bound x i p+1) ≤ bound (step x) i (p+1) := by
  have h := advance ⟨p%13,by omega⟩ (x (i+1)) (x (i+2)) (x (i+3))
    (x (i+4)) (x (i+5)) (x (i+6))
  simp only [depth,clock,Nat.mod_mod,show (p%13+1)%13=(p+1)%13 by omega] at h
  rw [hit,l.current] at s
  simp only [bound,step,show i+1-1=i by omega,l.current,Int.add_assoc,
    show i+2-1=i+1 by omega,show i+3-1=i+2 by omega,show i+4-1=i+3 by omega,
    show i+5-1=i+4 by omega]
  apply h
  intro w
  exact Bool.eq_false_iff.mpr fun u => s ⟨w,u⟩

theorem history (l : Lower x i p) (q : Quiet x i t) :
    min 16 t ≤ bound (run x t) i (p+t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have u : Quiet x i t := fun j h => q j (by omega)
    rw [run,←Nat.add_assoc]
    apply Nat.le_trans _ (progress (wall l u) (q t (by omega)))
    have e := ih u
    omega

/-- No restriction on the eastern half of the initial row. -/
theorem synchronizes (l : Lower x i p) (f : First x i t) (k : 16≤t) :
    (p+t)%13=11 ∧ run x t (i+2)=true ∧ run x t (i+3)=false := by
  have d := history l f.2
  rw [Nat.min_eq_left k,bound,f.1.2] at d
  have a := close ⟨(p+t)%13,by omega⟩ (run x t (i+2)) (run x t (i+3))
    (run x t (i+4)) (run x t (i+5))
  simp only [depth,clock,Nat.mod_mod] at a
  exact a ((wall l f.2).current.symm.trans f.1.1) d

/-- A first hit one tick sooner need not have phase eleven. -/
theorem sharp (i : Int) :
    Lower (lay i 11 0x4592) i 11 ∧ First (lay i 11 0x4592) i 15 ∧
    (11+15)%13=0 := by
  have a : inspect (fun _ v => v.testBit 0) 15 11 0x4592=true := by decide +kernel
  obtain ⟨r,v,h,g⟩ := inspected a i
  refine ⟨lower _ _ _,⟨⟨r.2.current.trans (by decide),?_⟩,fun j l => (r.1 j l).2⟩,rfl⟩
  rw [g,top]
  exact h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ancestry
