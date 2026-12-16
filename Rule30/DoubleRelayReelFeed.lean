import Rule30.DoubleRelayReelNandContact

/-!
An independent third digit in the NAND station. The variable sites
are exactly A at 3, B at 7 and C at 4. All eight inputs share the
same first command. The return command writes the next free C.
-/
namespace Rule30.DoubleRelay.Reel.Feed
open Packet Routing Routing.Op
open Plan.Packed (join)
open Nand (Pair gate first load middle frame)
set_option Elab.async false

def row (p : Pair) (c : Bool) := 35+8*p.1.toNat+128*p.2.toNat+16*c.toNat
def packet (x : Row) (p : Pair) (c : Bool) := Has x 0 8 (row p c)
def input (p : Pair) (c : Bool) : Pair := if c then p else (!p.1,true)
def update (p : Pair) (c : Bool) := Nand.update (input p c)
def key (h : Bool) := if h then 771637 else 771623
def restore (h : Bool) : Op := ⟨15,26,key h,13⟩
def pre (h : Bool) (y : Row) := load ((restore h).load y)
def aligned (x : Row) : Row := fun i => x (i-(-3))

variable {x y : Row} {p : Pair} {c h : Bool}

theorem truth (p : Pair) (c : Bool) : update p c =
    ((if c then !(p.1 && p.2) else p.1),p.1 == c) := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem fixed (i : Fin 8) (p : Pair) (c : Bool) :
    (row p c).testBit i.val=if i.val=3 then p.1 else if i.val=7 then p.2
    else if i.val=4 then c else (35:Nat).testBit i.val := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem packet.read (d : packet x p c) : Nand.read x=p ∧ x 4=c := by
  have e (p : Pair) (c : Bool) :
      (((row p c).testBit 3,(row p c).testBit 7),(row p c).testBit 4)=(p,c) := by
    obtain ⟨a,b⟩ := p
    decide +revert +kernel
  have z : (Nand.read x,x 4)=(p,c) :=
    (Prod.ext (Prod.ext (d 3 (by decide)).symm (d 7 (by decide)).symm)
      (d 4 (by decide)).symm).trans (e p c)
  exact Prod.mk.inj z

theorem original (p : Pair) : row p true=Nand.row p := by
  obtain ⟨a,b⟩ := p
  decide +revert +kernel

theorem safe (h : Bool) : (restore h).Safe := by cases h <;> constructor <;> decide +kernel

theorem prepare (l : LeftEq x (load y)) (d : packet x p c) :
    LeftEq (aligned x) (gate.load y) := by
  intro i hi
  by_cases small : i < -3
  · rw [aligned,l _ (by omega),Nand.load,show i- (-3) -3=i by omega]
  · let j : Fin 3 := ⟨(i+3).toNat,by omega⟩
    have u : (row p c).testBit j.val=(12383:Nat).testBit (12+j.val) := by
      have t (a b c : Bool) (j : Fin 3) :
          (row (a,b) c).testBit j.val=(12383:Nat).testBit (12+j.val) :=
        by decide +revert +kernel
      exact t _ _ _ _
    have q : (12383:Nat).testBit (12+j.val)=gate.load y (-15+↑(12+j.val)) :=
      (Routing.Op.ready Nand.safe y).1 _ (show 12+j.val<15 by omega)
    have a := (d j.val (by omega)).symm.trans (u.trans q)
    dsimp only [aligned]
    have v : (j.val:Int)=i+3 := by dsimp [j];omega
    rwa [show 0+(j.val:Int)=i-(-3) by omega,show -15+(↑(12+j.val):Int)=i by omega] at a

theorem alignedTurn (x : Row) : gate.turn (aligned x)=first x := by
  funext i
  change run (fun j => x (j-(-3))) 11 (i+11-15)=run x 11 (i-1)
  rw [Recurrent.translate]
  congr 1
  omega

theorem sent (l : LeftEq x (load y)) (d : packet x p c) : LeftEq (first x) y := by
  rw [← alignedTurn]
  exact (readied Nand.safe (prepare l d)).2

set_option maxHeartbeats 6000000 in
private theorem check (p : Pair) (c : Bool) :
    Check 20 (join 1 12 95 (row p c)) 11 4 (middle (input p c)) 6 := by
  obtain ⟨a,b⟩ := p
  unfold Check
  decide +revert +kernel

theorem merged (l : LeftEq x (load y)) (d : packet x p c) :
    Has (first x) 0 4 (middle (input p c)) := by
  have a := checked ((Nand.command l).append d) (check p c) (by decide)
  intro i hi
  rw [a i hi,first]
  congr 1
  omega

theorem contact (l : LeftEq x (load y)) (d : packet x p c) :
    run x 12 1=(!(update p c).1) := by
  have e := (merged l d).after (m:=2) 1 (by decide) 1 (by decide)
  have u (a b c : Bool) :
      (evolve (middle (input (a,b) c)) 1).testBit 1=(!(update (a,b) c).1) :=
    by decide +revert +kernel
  have f : run (first x) 1 2=run x 12 1 := by
    unfold first
    rw [Recurrent.translate,← run_add]
    rfl
  exact f.symm.trans (e.symm.trans (u _ _ _))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
private theorem table (p : Pair) (h : Bool) :
    Check 30 (join 1 26 (key h) (middle p)) 15 8 (row (Nand.update p) h) 8 := by
  obtain ⟨a,b⟩ := p
  unfold Check
  decide +revert +kernel

theorem returned (l : LeftEq x (pre h y)) (d : packet x p c) :
    LeftEq (frame x 1) y ∧ packet (frame x 1) (update p c) h := by
  have a : LeftEq x (load ((restore h).load y)) := l
  obtain ⟨b,s⟩ := readied (safe h) (sent a d)
  have r : frame x 1=(restore h).turn (first x) := by
    funext i
    change run x 26 (i-12*(1:Int))=run (fun j => run x 11 (j-1)) 15 (i+15-26)
    rw [Recurrent.translate,← run_add]
    congr 1
    omega
  rw [r]
  refine ⟨s,?_⟩
  have z : Has (first x) (-26) 26 (key h) := b
  have e := checked (z.append (merged a d)) (table (input p c) h) (by decide)
  intro i hi
  rw [update,e i hi]
  change run (first x) 15 (-26+15+i)=run (first x) 15 (0+i+15-26)
  congr 1
  omega

theorem keep (h : Bool) {m : Nat} (g : Pins x m y) :
    Pins (pre h x) (38+m) (pre h y) := by
  rw [show 38+m=12+(26+m) by omega]
  exact Nand.keep (Routing.Op.preserve (safe h) g)

end Rule30.DoubleRelay.Reel.Feed
