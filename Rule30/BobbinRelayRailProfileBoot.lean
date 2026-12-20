import Rule30.BobbinRelayRailProfileTable

/-!
Four startup transfers reach the recurring profiles. The input bit is
generated in ray 37. In the diagnostic copy the replacement v alone
determines which of the two recurring profiles is reached.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
open RingScan Carry
set_option Elab.async false

def choose (y v : Bool) (a b c d : Nat) := if y then (if v then d else c) else (if v then b else a)
def first (y : Bool) : Tape :=
  (if y then 0xe3ccfd7ee17fc7304e else 0xe3ccfd7ee1801e03b2 : Nat).testBit

def record (y v : Bool) : Tape :=
  (choose y v 0x185210229fedc2927e 0x18521022bfedc2927e
    0x185219d15b945226d2 0x185219d17b945226d2).testBit

def boot0 (y v : Bool) := line (choose y v
  202122121212121 202000202121000 202020202020002 202002121002122)
def boot1 (y v : Bool) := line (choose y v
  2120202212120221 2121002020212121 2121212122121021 2121002020020202)
def boot2 (y v : Bool) := line (choose y v
  202121002021210 202121002020202 202121212121021 202121002021212)
def boot3 (y v : Bool) := line (choose y v
  2120202212020202 2120202212022212 2120202212121212 2120202212022212)

theorem generated (y : Bool) :
    first y 37=true ∧ emit Hidden.idle (first y) 37=y := by
  decide +revert +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem data (y v : Bool) (i : Nat) (l : i<72) :
    first y i=Rec.concat (register false (Contact.wire y (!y))) 36 Contact.plate i ∧
    replace (emit Hidden.idle (first y)) 37 v i=record y v i := by
  have e (y v : Bool) (i : Fin 72) :
      first y i.val=Rec.concat (register false (Contact.wire y (!y))) 36 Contact.plate i.val ∧
      replace (emit Hidden.idle (first y)) 37 v i.val=record y v i.val := by
    decide +revert +kernel
  exact e y v ⟨i,l⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem route (y v : Bool) : walk (List.replicate 16 cold) (record y v) 72=boot0 y v := by
  decide +revert +kernel

theorem heads (y v : Bool) :
    boot0 y v=trits (key 1) ++ (boot0 y v).drop 3 ∧
    boot1 y v=trits (key 3) ++ (boot1 y v).drop 3 ∧
    boot2 y v=trits (key 1) ++ (boot2 y v).drop 3 ∧
    boot3 y v=trits (key 3) ++ (boot3 y v).drop 3 := by
  decide +revert +kernel

private theorem digits (q : Carry) : ∃ i : Fin 3,digit i.val=q := by
  cases q
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem onset00 (i j k : Fin 3) :
      let p : Signal := (digit i.val,digit j.val,digit k.val)
      extend (boot0 false false) 3 p=boot1 false false ∧
      extend (boot1 false false) 1 p=boot2 false false ∧
      extend (boot2 false false) 3 p=boot3 false false ∧
      extend (boot3 false false) 1 p=even false := by
    decide +revert +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem onset01 (i j k : Fin 3) :
      let p : Signal := (digit i.val,digit j.val,digit k.val)
      extend (boot0 false true) 3 p=boot1 false true ∧
      extend (boot1 false true) 1 p=boot2 false true ∧
      extend (boot2 false true) 3 p=boot3 false true ∧
      extend (boot3 false true) 1 p=even true := by
    decide +revert +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem onset10 (i j k : Fin 3) :
      let p : Signal := (digit i.val,digit j.val,digit k.val)
      extend (boot0 true false) 3 p=boot1 true false ∧
      extend (boot1 true false) 1 p=boot2 true false ∧
      extend (boot2 true false) 3 p=boot3 true false ∧
      extend (boot3 true false) 1 p=even false := by
    decide +revert +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
private theorem onset11 (i j k : Fin 3) :
      let p : Signal := (digit i.val,digit j.val,digit k.val)
      extend (boot0 true true) 3 p=boot1 true true ∧
      extend (boot1 true true) 1 p=boot2 true true ∧
      extend (boot2 true true) 3 p=boot3 true true ∧
      extend (boot3 true true) 1 p=even true := by
    decide +revert +kernel

theorem boot (y v : Bool) (q : Signal) :
    extend (boot0 y v) 3 q=boot1 y v ∧
    extend (boot1 y v) 1 q=boot2 y v ∧
    extend (boot2 y v) 3 q=boot3 y v ∧
    extend (boot3 y v) 1 q=even v := by
  rcases q with ⟨a,b,c⟩
  obtain ⟨i,rfl⟩ := digits a
  obtain ⟨j,rfl⟩ := digits b
  obtain ⟨k,rfl⟩ := digits c
  cases y <;> cases v
  · exact onset00 i j k
  · exact onset01 i j k
  · exact onset10 i j k
  · exact onset11 i j k

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile
