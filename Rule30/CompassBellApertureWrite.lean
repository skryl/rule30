import Rule30.CompassBellApertureTimed
import Rule30.CompassBellApertureShield

/-!
The stationary sender for one width n is at 12(n+1)+5. Until the
first data one it makes a fresh comparison for each input bit.
At source step 5i+1 the raw head is three sites to its right and
the sender is zero. Six ticks later the sender holds the bit.
The output then travels across all n+1 unchanged periods.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated.Probe
open List (replicate)
open Train (stream)

def slot (i : Nat) (b : Bool) (v : Symbols) := replicate i false++b::v
def location (w : Symbols) : Int := 12*↑(w.length+1)+5
def readTick (i : Nat) := 30*i+6
def writeTick (i : Nat) := 30*i+12
def due (w : Symbols) (i : Nat) := 6*(5*w.length+5*i+9)+1

theorem layers (w : Tape) (d : Nat) (j : Int) :
    board 3 (Delay.line w d) j=board 3 w (j-12*↑d) := by
  induction d generalizing j with
  | zero => simp [Delay.line]
  | succ d ih =>
    rw [Delay.line,Delay.copies.row,ih]
    congr 1
    omega

theorem bank (w : Symbols) : code.row w=board 3 (Delay.line (stream w) (w.length+1)) := by
  have h (d : Nat) : stream (replicate d false++w)=Delay.line (stream w) d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [List.replicate_succ,List.cons_append,Train.neutral,ih,Delay.line]
  rw [code,Train.installed,layout,h]

theorem carries {w : Tape} {k : Nat} (a : Waiting 3 w k) (d : Nat) :
    Waiting 3 (Delay.line w d) k ∧ word 3 (Delay.line w d) k=Delay.line (word 3 w k) d := by
  induction d with
  | zero => exact ⟨a,rfl⟩
  | succ d ih =>
    rw [Delay.line,Delay.line,Delay.copies.commutes (by decide) ih.1,ih.2]
    exact ⟨Delay.copies.waits (by decide) Delay.safe ih.1,rfl⟩

theorem restored {w : Symbols} {k : Nat} (a : Waiting 3 (stream w) k) :
    run (code.row w) (3*k)=board 3 (Delay.line (word 3 (stream w) k) (w.length+1)) := by
  obtain ⟨u,v⟩ := carries a (w.length+1)
  rw [bank,(u.passes (by decide)).1,v]

theorem before (i : Nat) (v : Symbols) :
    Waiting 3 (stream (replicate i false++v)) (10*i+8) := by
  rcases Generated.split v with ⟨n,rfl⟩|⟨j,u,rfl⟩
  · rw [List.replicate_append_replicate,Train.unchanged]
    intro k _ b
    exact Train.idle ((Aperture.correct 3 _ (by decide)).mpr ⟨k,b⟩)
  rw [←List.append_assoc,List.replicate_append_replicate]
  have q : Begins 3 (stream (true::u)) 8 := Delay.raised (Train.lead true u)
  intro k h
  exact (Train.first q (i+j)).1 k (by omega)

private theorem raised (i : Nat) (v : Symbols) :
    Matches (word 3 (stream (slot i true v)) (10*i+2)) 10 0x107 := by
  cases i with
  | zero =>
    have g : Matches (stream (true::v)) 12 0xe87 := Train.lead true v
    have h : Matches (word 3 (stream (true::v)) 1) 11 0x387 :=
      g.step (by decide) (by decide) (by decide +kernel)
    exact h.step (by decide) (by decide) (by decide +kernel)
  | succ i =>
    have q : Begins 3 (stream (true::v)) 8 := Delay.raised (Train.lead true v)
    have r := Train.first q i
    rw [slot,List.replicate_succ,List.cons_append,Train.neutral,
      show 10*(i+1)+2=8+10*i+4 by omega,word_add,
      Delay.copies.commutes (by decide) r.1]
    let u := pad 3 12 (word 3 (stream (replicate i false++true::v)) (8+10*i))
    have a : Matches u 14 0xc87 := Delay.extend r.2
    have b : Matches (word 3 u 1) 13 0x1887 :=
      a.step (by decide) (by decide) (by decide +kernel)
    have c : Matches (word 3 u 2) 11 0x687 :=
      b.step (by decide) (by decide) (by decide +kernel)
    have d : Matches (word 3 u 3) 11 0x387 :=
      c.step (by decide) (by decide) (by decide +kernel)
    exact d.step (by decide) (by decide) (by decide +kernel)

private theorem low (i : Nat) (v : Symbols) {k : Nat} (a : k≤10*i+8) :
    Matches (word 3 (stream (slot i false v)) k) 12 0xc87 := by
  have s : slot i false v=false::(replicate i false++v) := by
    have e := List.replicate_succ' (a:=false) (n:=i)
    rw [List.replicate_succ] at e
    rw [slot,←show [false]++v=false::v from rfl,←List.append_assoc,←e,List.cons_append]
  rw [s,Train.neutral,Delay.copies.commutes (by decide) (fun j h => before i v j (by omega))]
  exact Delay.block _

theorem segments (i : Nat) (b : Bool) (v : Symbols) :
    let w := slot i b v
    Matches (word 3 (stream w) (10*i+2)) 10 (if b then 0x107 else 0x087) ∧
    Matches (word 3 (stream w) (10*i+4)) 9 (if b then 0x1e7 else 0x087) := by
  dsimp only
  cases b
  · exact ⟨((low i v (k:=10*i+2) (by omega)).shorten (k:=10) (by decide)).reduce,
      ((low i v (k:=10*i+4) (by omega)).shorten (k:=9) (by decide)).reduce⟩
  have h := raised i v
  have a : Matches (word 3 (stream (slot i true v)) (10*i+3)) 9 0x147 :=
    h.step (by decide) (by decide) (by decide +kernel)
  exact ⟨h,a.step (by decide) (by decide) (by decide +kernel)⟩

theorem live (i : Nat) (b : Bool) (v : Symbols) :
    let w := slot i b v
    run (code.row w) (readTick i) (location w+3)=b ∧
    run (code.row w) (readTick i) (location w)=false ∧
    run (code.row w) (writeTick i) (location w)=b := by
  let w := slot i b v
  have h (k : Nat) (a : k≤8) : Waiting 3 (stream w) (10*i+k) :=
    fun j r => before i (b::v) j (by omega)
  dsimp only
  rw [readTick,writeTick,show 30*i+6=3*(10*i+2) by omega,
    show 30*i+12=3*(10*i+4) by omega,restored (h 2 (by decide)),restored (h 4 (by decide))]
  obtain ⟨u,z⟩ := segments i b v
  have x : location w+3-12*↑(w.length+1)=↑(8:Nat) := by unfold location;omega
  have y : location w-12*↑(w.length+1)=↑(5:Nat) := by unfold location;omega
  rw [layers,layers,layers,x,y,upper,upper,upper,u _ (by decide),u _ (by decide),z _ (by decide)]
  cases b <;> decide

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Generated.Probe
