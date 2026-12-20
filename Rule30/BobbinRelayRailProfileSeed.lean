import Rule30.BobbinRelayRailProfileRelease

/-!
A literal one-site input for the recurring profiles. The only initial
difference lies at site -1. At tick one Rule 30 writes the input to
site -2. Its value alone determines which profile appears after the
first four ordinary instructions, even under a single diagnostic edit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Seed
open RingScan Carry Shadow.Control
set_option Elab.async false

def header (y : Bool) : Tape := (if y then 0xaa59 else 0xaa5b : Nat).testBit

def entry (y : Bool) (s : Tape) := Rec.concat (header y) 21 (scan s)

def change (y v : Bool) (s : Tape) := replace (push (entry y s)) 3 v

def word (y v : Bool) : Tape :=
  (choose y v 0x357a5 0x357ad 0x357a7 0x357af).testBit

def stage0 (y v : Bool) := line (choose y v
  202120020212100 202121212020221 202000212121202 202121002210002)
def stage1 (y v : Bool) := line (choose y v
  2120202212022102 2120202212002122 2121002020020221 2120202212020202)

theorem differs (s : Tape) (i : Nat) :
    entry false s i≠entry true s i ↔ i=1 := by
  by_cases h : i<21
  · have e (j : Fin 21) : header false j.val≠header true j.val ↔ j.val=1 := by
      decide +revert +kernel
    rw [entry,entry,Rec.concat,Rec.concat,if_pos h,if_pos h];exact e ⟨i,h⟩
  simp [entry,Rec.concat,h,show i≠1 by omega]

theorem clear (y : Bool) (s : Tape) : entry y s 2=false ∧ push (entry y s) 3=y := by
  cases y <;> exact ⟨rfl,rfl⟩

theorem fresh (y v : Bool) (s : Tape) : drop (change y v s) 21=s := by
  have a : entry y s 19=false := by cases y <;> rfl
  have b : entry y s 20=false := by cases y <;> rfl
  have e : drop (change y v s) 21=drop (push (entry y s)) 21 := by
    funext i;exact if_neg (by omega : 21+i≠3)
  rw [e,show 21=19+2 by decide,clean _ _ a b,entry,Rec.tail,invert]

theorem initial (y v : Bool) (s : Tape) : Carries (change y v s) 21 (stage0 y v) s := by
  have h (i : Nat) (l : i<21) : change y v s i=word y v i := by
    have e (y v : Bool) (i : Fin 21) :
        replace (push (header y)) 3 v i.val=word y v i.val := by
      decide +revert +kernel
    have a : push (entry y s) i=push (header y) i :=
      through (n:=21) (fun _ l => if_pos l) 1 i l
    rw [change,←e y v ⟨i,l⟩,replace,replace,a]
  have e (y v : Bool) : walk (List.replicate 16 cold) (word y v) 21=stage0 y v := by
    decide +revert +kernel
  exact ⟨(launch h 16).trans (e y v),fresh _ _ _⟩

theorem heads (y v : Bool) :
    stage0 y v=trits (key 1) ++ (stage0 y v).drop 3 ∧
    stage1 y v=trits (key 3) ++ (stage1 y v).drop 3 := by
  decide +revert +kernel

private theorem digits (q : Carry) : ∃ i : Fin 3,digit i.val=q := by
  cases q
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
theorem path (y v : Bool) (q : Signal) :
    extend (stage0 y v) 3 q=stage1 y v ∧
    extend (stage1 y v) 1 q=even (!v) := by
  have e (i j k : Fin 3) (y v : Bool) :
      let q : Signal := (digit i.val,digit j.val,digit k.val)
      extend (stage0 y v) 3 q=stage1 y v ∧
      extend (stage1 y v) 1 q=even (!v) := by
    decide +revert +kernel
  rcases q with ⟨a,b,c⟩
  obtain ⟨i,rfl⟩ := digits a
  obtain ⟨j,rfl⟩ := digits b
  obtain ⟨k,rfl⟩ := digits c
  exact e i j k y v

theorem start (y v : Bool) (s : Tape) :
    Carries (passes (change y v (blank 4 s)) 12) 165 (even v) s := by
  have t₀ := initial y v (blank 4 s)
  have t₁ := (transition (s:=blank 3 s) t₀ (heads y v).1 (fun q => (path y v q).1)).2
  have t₂ := (transition (s:=blank 2 s) t₁ (heads y v).2 (fun q => (path y v q).2)).2
  have t₃ := (between (s:=blank 1 s) t₂).2
  have t₄ := (after (s:=s) t₃).2
  rw [Bool.not_not] at t₄
  exact t₄

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Seed
