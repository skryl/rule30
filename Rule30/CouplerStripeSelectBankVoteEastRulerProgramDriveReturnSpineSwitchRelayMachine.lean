import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMachineCycle
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayCompile

/-! A finite calibrated prefix followed by unbounded
dispatch. Every output of the four-phase selector starts
a relay on the same row. The initial launch sees the
program supplied to the loader. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def home (r : Machine) := (root ⟨false,r.g,r.z,r.u,r.v,r.w⟩).row

def board (r : Machine) (us : List Table) := load (home r) 0 (-38) 988 0 us

def startAt (m : Nat) := 8192*m+988

def runBit (s : Bool) (us : List Table) := us.foldl (fun b u => applyBit u b) s

variable {x : Row} {j i : Int} {t : Nat}

theorem aligned (r : Machine) (us : List Table) :
    Shared (-39) (board r us) (home r) := by
  rw [show (-39:Int)=site (-38) 0-1 by decide]
  exact (compile (home r) 0 (-38) 988 0 us).east

theorem suffix (r : Machine) (us : List Table) :
    Suffix (board r us) 0 (-35) (bits false false false true false ⟨r.g,r.z⟩) := by
  intro i
  rw [start,aligned r us _ (by omega),←start (home r)]
  exact easternPanel i
where
  easternPanel : Suffix (home r) 0 (-35) (bits false false false true false ⟨r.g,r.z⟩) :=
    Selector.eastern ⟨false,r.g,r.z,r.u,r.v,r.w⟩

theorem beacon (r : Machine) (us : List Table) : Flow.Beacon (board r us) 0 :=
  Holds.beacon (show Holds _ false false false true false from trim (suffix r us))

theorem extent (r : Machine) (us : List Table) :
    (∀i,i< (-39:Int)-3*↑us.length → board r us i=false) ∧
    (∀i,0<i → board r us i=false) := by
  have u := valid ⟨false,r.g,r.z,r.u,r.v,r.w⟩
  constructor
  · intro i e
    have q := (compile (home r) 0 (-38) 988 0 us).west i (by unfold site;omega)
    exact q.trans (u.left.2 _ (by change i< -39;omega))
  intro i e
  exact (aligned r us _ (by omega)).trans (u.east _ (by omega))

theorem original (r : Machine) (us : List Table) : Machine.state (board r us) 0=r := by
  obtain ⟨_,b,c,d,e,f,_⟩ := pinsDown ⟨false,r.g,r.z,r.u,r.v,r.w⟩ []
  dsimp only [Machine.state,Nat.mul_zero]
  rw [start,start,start,start,start,aligned r us _ (by decide),aligned r us _ (by decide),
    aligned r us _ (by decide),aligned r us _ (by decide),aligned r us _ (by decide)]
  exact (show ∀g z u v w (a : Machine),g=a.g → z=a.z → u=a.u → v=a.v → w=a.w →
    (⟨g,z,u,v,w⟩:Machine)=a by rintro _ _ _ _ _ ⟨_,_,_,_,_⟩ rfl rfl rfl rfl rfl;rfl)
    _ _ _ _ _ r b c d e f

theorem recurring (r : Machine) (us : List Table) (m : Nat) :
    let x := board r us
    let p := Machine.state x m
    let t := startAt m
    Machine.Visit x m p ∧
    output x 0 (-38) t 0=(p.w ^^ select (Machine.key x m) p.u p.v) ∧
    ∀n,output x 0 (-38) t (n+1)=applyBit (entry x 0 (-38) t n) (output x 0 (-38) t n) := by
  have q := Machine.forever (suffix r us) m
  refine ⟨q,?_,handoff (beacon r us) (by decide) _⟩
  rw [output,state,date,site,port,Int.natCast_zero,Int.mul_zero,Int.sub_zero,←same]
  exact q.read

theorem loadedPrefix (r : Machine) (us : List Table) (n : Nat) (h : n<us.length) :
    entry (board r us) 0 (-38) 988 n=us[n] := by
  simpa only [Nat.zero_add] using (compile (home r) 0 (-38) 988 0 us).table n h

theorem execution (h : Flow.Beacon x j) (l : i+1<j) (t n : Nat) (us : List Table)
    (e : ∀k (a : k<us.length),entry x j i t (n+k)=us[k]) :
    output x j i t (n+us.length)=runBit (output x j i t n) us := by
  induction us generalizing n with
  | nil => rfl
  | cons u us ih =>
    have a : entry x j i t n=u := e 0 (by simp)
    have b : ∀k (a : k<us.length),entry x j i t (n+1+k)=us[k] := by
      intro k g
      rw [show n+1+k=n+(k+1) by omega]
      exact e (k+1) (by simpa using g)
    rw [show n+(u::us).length=n+1+us.length by simp;omega,ih _ b,handoff h l,a]
    rfl

theorem programmed (r : Machine) (us : List Table) :
    let x := board r us
    let t := date x 0 (-38) 988 us.length
    t≤988+us.length*(40+3*us.length) ∧
      Rule30.run x t (site (-38) us.length+↑t)=
        runBit (r.w ^^ select r.address r.u r.v) us := by
  have a := execution (beacon r us) (by decide : (-38:Int)+1<0) 988 0 us
    (by intro k h;rw [Nat.zero_add];exact loadedPrefix _ _ k h)
  have y := (recurring r us 0).2.1
  rw [(recurring r us 0).1.form,original] at y
  change output (board r us) 0 (-38) 988 0=_ at y
  rw [Nat.zero_add,y] at a
  simp only [output,state,port,right] at a
  refine ⟨?_,a⟩
  have w := timeBound (board r us) 0 (-38) 988 us.length
  rw [show ((0:Int)- -38).toNat+3*us.length+2=40+3*us.length by omega] at w
  exact w

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay
