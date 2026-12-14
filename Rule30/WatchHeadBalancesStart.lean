import Rule30.WatchHeadBalancesRows

/-!
A 512-tick lead-in before the first counted operation. A diagnostic
may replace one address cell at tick 186. Every lower input amount is
still correct when the first operation starts. The scratch W can vary.
-/
namespace Rule30.HeadBalances
open PhaseReader (atSite shift)
open Ruler (frame)

def Bits.prior (s : Bits) : Bits :=
  let q := !s.q
  let a := s.a ^^ s.q
  let b := s.b ^^ q
  let u := s.u ^^ branch q a b
  ⟨q,a,b,u,s.w ^^ gate q a b u⟩

theorem Bits.inverse (s : Bits) : s.prior.step=s := by
  rcases s with ⟨q,a,b,u,w⟩
  decide +revert +kernel

def initial (s : Counts) := patch (s.left+512) (s.right-512) s.bits.prior

def test (s : Counts) (p : Bool) :=
  HeadSplit.put (run (initial s) 186) (s.right-339) p

def request (s : Counts) (p : Bool) : Counts :=
  { s with q:=p, w:=(restored s.bits.prior p).w }

theorem ready (s : Counts) : Form (initial s) (s.left+512) (s.right-512) s.bits.prior := by
  have b : s.left+512<s.right-512-17 := by
    cases s with
    | mk x y q h u w =>
      cases q <;> cases h <;> simp [Counts.left,Counts.right,measure] <;> omega
  exact prepared b _

theorem ordinary (s : Counts) : Holds (run (initial s) 512) s := by
  have u := (ready s).next
  rwa [Int.add_sub_cancel,Int.sub_add_cancel,Bits.inverse] at u

theorem lap_write (s : Counts) :
    run (initial s) 7 (s.right-518)=s.q ∧
    run (initial s) 186 (s.right-339)=s.q ∧
    run (initial s) 512 (s.right-13)=s.q := by
  have h := (ready s).port
  have a := h.lap.2.2.1
  have b := h.again.trans a
  have c := (Form.port (ordinary s)).read.1
  rw [frame,shift,show s.right-512+(-13+↑(7:Nat))=s.right-518 by omega] at a
  rw [frame,shift,show s.right-512+(-13+↑(186:Nat))=s.right-339 by omega] at b
  rw [atSite,show s.right+(-13)=s.right-13 by omega] at c
  simp only [Bits.prior,Counts.bits,Bool.not_not] at a b
  exact ⟨a,b,c⟩

theorem no_edit (s : Counts) : test s s.q=run (initial s) 186 := by
  funext i
  rw [test,HeadSplit.put]
  split
  · subst i;exact (lap_write s).2.1.symm
  rfl

theorem answered (s : Counts) (p : Bool) (h : s.half=false) :
    Holds (run (test s p) 326) (request s p) := by
  let r := s.right-326
  have j : s.left+326 < s.right-339 := by
    have a := s.bounds
    omega
  have a : Center.Edge (test s p) (s.left+326) := by
    have z := (ready s).left.after 186
    rw [show s.left+512-↑(186:Nat)=s.left+326 by omega] at z
    constructor
    · rw [test,HeadSplit.put,if_neg (by omega)]
      exact z.1
    intro i hi
    rw [test,HeadSplit.put,if_neg (by omega)]
    exact z.2 i hi
  have b : atSite (test s p) r = rewrite (atSite (initial s) (s.right-512)) p := by
    funext i
    rw [test,atSite,HeadSplit.put,rewrite,HeadSplit.put,frame,shift]
    simp only [show r+i=s.right-339 ↔ i= -13 by unfold r;omega,
      show r+i=s.right-512+(i+↑(186:Nat)) by unfold r;omega]
    simp only [show s.right-512+(i+↑(186:Nat))=s.right-339 ↔ i= -13 by omega]
  have f : (request s p).left=s.left ∧ (request s p).right=s.right := by
    simp [Counts.left,Counts.right,request,measure,h]
  rw [Holds,f.1,f.2]
  constructor
  · simpa only [show s.left+326-↑(326:Nat)=s.left by omega] using a.after 326
  have u := (ready s).port.edit p
  rw [←b,←translated,show r+↑(326:Nat)=s.right by unfold r;omega] at u
  have eq : (request s p).bits=restored s.bits.prior p := by
    change ({s.bits with q:=p,w:=(restored s.bits.prior p).w} : Bits)=_
    rw [restored,Bits.inverse]
  rw [eq]
  exact u

theorem choice (s : Counts) (h : s.half=false) (q : Bool) :
    let y := run (test s q) 326
    let a := request s q
    let z := run y 512
    let out := observe z a.next.left (a.next.right+5)
    (observe y s.left (s.right+5)).a=s.a ∧
    (observe y s.left (s.right+5)).b=s.b ∧
    out.a=s.a+(!q).toNat ∧ out.b=s.b+q.toNat ∧
    ∀ m, Holds (run y (512*m)) (a.iterate m) := by
  have a := answered s q h
  have b : (request s q).left=s.left ∧ (request s q).right=s.right := by
    simp [Counts.left,Counts.right,request,measure,h]
  dsimp only
  have c := a.read.2.2
  rw [b.1,b.2] at c
  rw [c,a.advance.read.2.2]
  exact ⟨rfl,rfl,rfl,rfl,a.always⟩

end Rule30.HeadBalances
