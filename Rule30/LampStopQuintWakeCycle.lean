import Rule30.LampStopQuintWakeStock

/-!
A self-clocked two-bit counter plus a retained data bit on the
60-site periodic stock. The eight incoming patches overlap two
underflow wakes. The eastern half-line beyond the patch is arbitrary.
-/
namespace Rule30.LampStop.Quint.Wake
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

abbrev Index := Fin 4
def next (i : Index) : Index := ⟨(i.val+1)%4,by omega⟩
def size : Bool → Index → Nat
  | false,0 => 626
  | false,1 => 629
  | false,2 => 630
  | false,3 => 630
  | true,0 => 628
  | true,1 => 630
  | true,2 => 629
  | true,3 => 622

def word : Bool → Index → Nat
  | false,0 => 0x1d32e5ec53397084174b60bb74756ccd3c7b80fcec8c8a356fd209ae056d4b2cb3d1b6e661411702a40282c33d6b3bccfc4e2d19f2354acee6539db0e6b5406f7d2e102dc569922531003af254413
  | false,1 => 0xbb43a2a2a991ba996cbedfd0d9ff0776d24205091340cabc73cc03f3be3458f93a4379d7d4ec6e047fddea2d0d32e415fa565540686441e5dfad0a5912e43c1984417a7882d5922531003af254413
  | false,2 => 0x26e730ecab0b93c75e2d74e05ffd43ef55e02f0ba480e6be09f35f98b852fffdd34e305206c317fe40282c33d6b3bccfc4e2d19f2354acee6539db0e6b5406f7d2e102dc569922531003af254413
  | false,3 => 0x11bc1ec286800a7857ab40602ce948bf25ea14fe1aeabc427c94780c52b4a92620be1e05e133ea5c47fddea2d0d32e415fa565540686441e5dfad0a5912e43c1984417a7882d5922531003af254413
  | true,0 => 0x107d21b5c4d9a1447633f5cc5dd18dd4c92b62b7d0de6a99cc1e49b838bfcf8ff7308e3022d380b15a9ab323449dafcd0340f73a174290d4e849a6dd895e3e243dfb7ae5990f28310298fa0605e93
  | true,1 => 0x2f197e9eace0d78435e07456c7d43141e15bbd1b972f4bb48349859e70ed6cb3e2c00fa34a2842a3fca20c4ec164ca9430e410adee5921b2ab9fc10963c7ea15c280f1a445da7fc310298fa0605e93
  | true,2 => 0xd464e65fdcffaafce71ef8b0ec3cd8394d6b2cd573d9373a2717e432a98e4ed39041fdba3602dcde5a9ab323449dafcd0340f73a174290d4e849a6dd895e3e243dfb7ae5990f28310298fa0605e93
  | true,3 => 0x27359e8e9cf0acff9dacb5f770f8024af91a34e87ede2702aa179346635c8223d5c3563238e9ad03a20c4ec164ca9430e410adee5921b2ab9fc10963c7ea15c280f1a445da7fc310298fa0605e93

def Live (x : Row) (j : Int) (b : Bool) (i : Index) :=
  Patch x j (size b i) (word b i)

theorem table (b : Bool) (i : Index) :
    check (size b i) (word b i) (size b (next i)) (word b (next i))=true := by
  revert b i
  decide +kernel

def stage (i : Index) (k : Nat) : Index := ⟨(i.val+k)%4,by omega⟩

variable {x : Row} {j : Int} {b : Bool} {i : Index}

theorem Live.advance (h : Live x j b i) :
    Live (run x 90) (j-30) b (next i) :=
  Patch.move h (table b i)

theorem Live.visit (h : Live x j b i) (k : Nat) :
    Live (run x (90*k)) (j-30*k) b (stage i k) := by
  induction k with
  | zero =>
    have e : stage i 0=i := by apply Fin.ext;change (i.val+0)%4=i.val;omega
    simpa [e,run]
  | succ k ih =>
    have e : stage i (k+1)=next (stage i k) := by
      apply Fin.ext;change (i.val+(k+1))%4=( (i.val+k)%4+1)%4;omega
    rw [e,Nat.mul_succ,run_add,show j-30*↑(k+1:Nat)=j-30*↑k-30 by omega]
    exact ih.advance

def lo (i : Index) := i.val.testBit 0
def hi (i : Index) := i.val.testBit 1

theorem Live.taps (h : Live x j b i) :
    x (j+7)=b ∧ x (j+75)=lo i ∧ x (j+314)=hi i ∧ x (j+376)=hi (next i) ∧
    x (j+525)=(lo i && hi i) ∧ x (j+359)=(b && lo i && hi i) := by
  have s : ∀b i, 525<size b i := by decide +kernel
  have q := s b i
  have read (n : Nat) (l : n<size b i) : x (j+n)=(word b i).testBit n :=
    (show Patch _ _ _ _ from h).2 n l
  rw [show (7:Int)=↑(7:Nat) by rfl,show (75:Int)=↑(75:Nat) by rfl,
    show (314:Int)=↑(314:Nat) by rfl,show (376:Int)=↑(376:Nat) by rfl,
    show (525:Int)=↑(525:Nat) by rfl,show (359:Int)=↑(359:Nat) by rfl,
    read 7 (by omega),read 75 (by omega),read 314 (by omega),read 376 (by omega),
    read 525 (by omega),read 359 (by omega)]
  clear h q read
  revert b i
  decide +kernel

end Rule30.LampStop.Quint.Wake
