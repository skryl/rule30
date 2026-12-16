import Rule30.ForwardLoomBraidTwin110Period

/-! Substitution at any Rule 110 instruction, with all later commands
preserved. A family of programs computes the two inputs by consecutive
NAND operations on the same orbit, with arbitrary storage delay. -/
namespace Rule30.ForwardLoom.Braid.Twin110
open Routing.Op (LeftEq)
open Scan (rule110)

theorem Program.replaced (p : Program) (s : Data) (e : Row) (k r : Nat)
    (m : Mode) (c : Bool) (d : p.cmd k=.rule m c) (u : Data) (w : Bool) :
    let x := p.atTurn (p.seed s e) 0 k
    let y := p.atTurn (altered x u w) (k+1) r
    run (pins x u) 20 (-6)=c ∧
    LeftEq y (p.deck (k+1+r)) ∧ Holds y (p.value (turn m u w) (k+1) r) := by
  obtain ⟨l,h⟩ := p.runAll s e k
  have a := l.trans (p.installed k)
  rw [d,Cmd.load] at a
  obtain ⟨_,j,f,g⟩ := substitute a h u w
  exact ⟨j,p.follow _ _ r f g⟩

theorem Program.ruleAt (p : Program) (s : Data) (e : Row) (k : Nat)
    (m : Mode) (c : Bool) (d : p.cmd k=.rule m c) :
    let x := p.seed s e
    let T := p.ticks 0 k
    let J := p.site 0 k
    let a := run x T (J+11)
    let b := run x T (J+7)
    let z := run x (T+32)
    run x (T+20) (J-6)=c ∧ (z (J-8),z (J-12))=(rule110 a b c,m.eval b c) := by
  obtain ⟨l,h⟩ := p.runAll s e k
  have a := l.trans (p.installed k)
  rw [d,Cmd.load] at a
  obtain ⟨u,t,_,g⟩ := ordinary a h
  have w := g.read
  rw [←u] at w
  rw [next,Program.atTurn,view_run,view,view,view,view,view,view,←run_add] at w
  rw [Program.atTurn,view_run,view,←run_add] at t
  dsimp only
  exact ⟨t,w⟩

def nandRun (s : Data) : Nat → Data
  | 0 => s
  | k+1 => shift true (nandRun s k)

theorem three (s : Data) : shift true (shift true (shift true (shift true s)))=shift true s := by
  have g : ∀a b : Bool,shift true (shift true (shift true (shift true (a,b))))=
      shift true (a,b) := by decide +kernel
  exact g _ _

theorem delayed (s : Data) (k : Nat) :
    nandRun s (3*k+2)=shift true (shift true s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3*(k+1)+2=3*k+2+1+1+1 by omega,nandRun,nandRun,nandRun,ih,three]

def delayedProgram (k : Nat) : Program :=
  ⟨fun r => if r<3*k+2 then .logic true else .rule ⟨true,true⟩ true⟩

theorem prefixRun (k n : Nat) (h : n≤3*k+2) (s : Data) :
    let p := delayedProgram k
    p.value s 0 n=nandRun s n ∧ p.ticks 0 n=16*n ∧ p.width 0 n=24*n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨u,v,w⟩ := ih (by omega)
    have z : (delayedProgram k).cmd (0+n)=.logic true := if_pos (by omega)
    dsimp only
    rw [Program.value,Program.ticks,Program.width,z,u,v,w,nandRun,Cmd.eval,Cmd.ticks,Cmd.width]
    exact ⟨rfl,by omega,by omega⟩

set_option maxRecDepth 5000 in
theorem twoNands (k : Nat) (s : Data) (e : Row) :
    let x := (delayedProgram k).seed s e
    let n := 3*k+2
    let J := -8*(n:Int)
    let u := shift true (shift true s)
    (run x (16*n) (J+11),run x (16*n) (J+7))=u ∧
    run x (16*n+20) (J-6)=true ∧
    run x (16*n+32) (J-8)=rule110 u.1 u.2 true := by
  let n := 3*k+2
  let p := delayedProgram k
  have d : p.cmd n=.rule ⟨true,true⟩ true := if_neg (by unfold n;omega)
  obtain ⟨u,v,w⟩ := prefixRun k n (by unfold n;omega) s
  have j : p.site 0 n= -8*(n:Int) := by
    rw [Program.site,v,w]
    omega
  have r := p.observe s e n
  have t := p.ruleAt s e n _ _ d
  dsimp only at r t
  rw [u,delayed,j,v] at r
  rw [j,v] at t
  have v1 := congrArg Prod.fst t.2
  have v2 := congrArg (fun z : Data => rule110 z.1 z.2 true) r
  dsimp only at v1 v2
  exact ⟨r,t.1,v1.trans v2⟩

theorem causalCases :
    let f := fun s : Data => shift true (shift true s)
    f (false,false)=(true,true) ∧ f (false,true)=(true,false) ∧
    f (true,true)=(false,true) ∧ rule110 true true true=false ∧
    rule110 true false true=true ∧ rule110 false true true=true := by decide +kernel

end Rule30.ForwardLoom.Braid.Twin110
