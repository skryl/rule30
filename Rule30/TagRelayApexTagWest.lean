import Rule30.TagRelayApexTagRun

/-! The 1437 sites below a live tag message. The following visit
contributes its last 884 launch cells, eight spin loaders contribute
184 more, and the landing contributes 369. Checking a candidate
west word uses forward updates with the loader's boundary history. -/
namespace Rule30.TagRelay.Apex.Tag
open HiddenTile
open Rule30.Packet (Has agree)
open Plan.Packed (join bit update join_left join_right update_bit)
open Restart (ladder rewind under)
open Fir (view)

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
set_option Elab.async false

def cutWest : Nat := 0x1193871b505d57c7d259db1d08e37d083e8eb47ebfc9adf4bcea1b844b8e4dbd6fb639028ce918dbda7efcd070b5713172b6ecd6585dcfe4388c9e65eec721fd59d45fcd204b914e59bb3242c956d7324ee9dd13291a9116fa999eb85939ecd4c4957cb11ca469814807de69ff26d1c26153540b74300ee04e6d9a7ba678ffeace5906dbb85f106a6dc408105caa403aae43d66981ffe811088ae223817dc11a775ae8cde5934e175a9071a61f2a1f1acc7620e6
def printWest : Nat := 0x89b368bbbd81ef8bea9222c95e4e994e816b47ebfc9adf4bcea1b844b8e4dbd6fb639028ce918dbda7efcd070b5713172b6ecd6585dcfe4388c9e65eec721fd59d45fcd204b914e59bb3242c956d7324ee9dd13291a9116fa999eb85939ecd4c4957cb11ca469814807de69ff26d1c26153540b74300ee04e6d9a7ba678ffeace5906dbb85f106a6dc408105caa403aae43d66981ffe811088ae223817dc11a775ae8cde5934e175a9071a61f2a1f1acc7620e6

private def drive (c : Nat → Nat) (m : Nat) : Nat → Nat → Nat → Nat
  | _,0,z => z
  | t,d+1,z => drive c m (t+1) d (update 1 (join 1 m z (c t)))

private theorem back {q m z : Nat} {y : Nat → Bool}
    (h : ∀ i, i<m → (update 1 (join 1 m z q)).testBit (m-i-1)=y i)
    (i : Nat) (l : i≤m) :
    ladder q y i=((join 1 m z q).testBit (m-i),(join 1 m z q).testBit (m-i+1)) := by
  induction i with
  | zero =>
    have a := join_right (L:=1) (n:=m) (x:=z) (y:=q) (j:=0) (i:=m) (by omega)
    have b := join_right (L:=1) (n:=m) (x:=z) (y:=q) (j:=0) (i:=m+1) (by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero,Nat.sub_self,Nat.add_sub_cancel_left] at a b
    rw [ladder,Nat.sub_zero,a,b]
  | succ i ih =>
    have e := update_bit (L:=1) (i:=m-i-1) (j:=0) (join 1 m z q)
    simp only [bit,Nat.one_mul,Nat.add_zero,show m-i-1+1=m-i by omega,
      show m-i-1+2=m-i+1 by omega] at e
    rw [ladder,ih (by omega),←h _ (by omega),e,show m-(i+1)=m-i-1 by omega,
      show m-i-1+1=m-i by omega]
    simp [Station.prepend,localRule]

private theorem inverse {c : Nat → Nat} {y : Nat → Bool} {m t d z : Nat}
    (h : ∀ i, i<m → (drive c m t d z).testBit (m-i-1)=y i)
    (i : Nat) (l : i<m) : z.testBit (m-i-1)=rewind c t d y i := by
  induction d generalizing t z i with
  | zero => exact h _ l
  | succ d ih =>
    rw [drive] at h
    have p := back (show ∀i, i<m → (update 1 (join 1 m z (c t))).testBit (m-i-1)=
      rewind c (t+1) d y i from fun i b => ih h i b) (i+1) (by omega)
    have e := join_left (L:=1) (x:=z) (y:=c t) (n:=m) (i:=m-i-1) (j:=0)
      (by decide) (by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at e
    simp only [rewind,p,show m-(i+1)=m-i-1 by omega]
    exact e.symm

private def attach (c : Nat → Nat) (d w a : Nat) (y : Row) : Row := fun j =>
  if j< -↑w then under c (↑d-↑w) d (view y (↑w-↑d)) j else a.testBit (j+↑w).toNat

private theorem attached {c : Nat → Nat} {y : Row} {m d w a z : Nat}
    (h : Has y (-↑m) m (drive c m 0 d z)) (u : agree w (z>>>m) a=true) :
    Has (attach c d w a y) (-↑(m+w:Nat)) (m+w) z := by
  intro i l
  rw [attach]
  split
  · rename_i p
    have e := inverse (t:=0) (d:=d) (m:=m) (c:=c) (z:=z)
      (y:=fun r => view y (↑w-↑d) (↑d-↑w-↑r-1)) (by
        intro j b
        simp only [h _ (show m-j-1<m by omega),view]
        congr 1;omega) (m-i-1) (by omega)
    rw [under,show (↑d-↑w-↑d-(-↑(m+w:Nat)+↑i)-1 : Int).toNat=m-i-1 by omega]
    rwa [show m-(m-i-1)-1=i by omega] at e
  · rename_i p
    have v := congrArg (fun r => Nat.testBit r (i-m)) (beq_iff_eq.mp u)
    have q : i-m<w := by omega
    rw [show (-↑(m+w:Nat)+↑i+↑w : Int).toNat=i-m by omega]
    simpa [Nat.testBit_and,q,Nat.testBit_shiftRight,show m+(i-m)=i by omega] using v

private def launchBits := Fixed.shared >>> 3083

private theorem launch_tail (n : Nat) : Has (Stream.tape program n) (-884) 884 launchBits := by
  have p := (Stream.execute program 0 n).base
  have a := Stream.next program 0 n
  have b := Fixed.ready (Stream.state program 0 n)
  have e := Beacon.identical (r:=reader) (n:=distance spins)
    (y:=(step n).west (carry spins (Stream.tape program (n+1)))) a b (far spins)
  intro i h
  rw [←p _ (by omega),e _ (by omega) (by omega),b.base _ (by omega),
    Fixed.lower,if_neg (by omega),launchBits,Nat.testBit_shiftRight]
  congr 1;omega


private def layers : Nat → Nat → Bool
  | 0,z => agree 884 launchBits z
  | k+1,z =>
    let m := 884+23*k
    agree 23 (z>>>m) Holly.Home.Sixteen.command &&
      layers k (drive Holly.Home.Sixteen.clock m 0 16 z)

private theorem carried {y : Row} (h : Has y (-884) 884 launchBits)
    {k z : Nat} (g : layers k z=true) :
    Has (carry k y) (-↑(884+23*k:Nat)) (884+23*k) z := by
  induction k generalizing z with
  | zero => exact h.replace (by decide) g
  | succ k ih =>
    simp only [layers,Bool.and_eq_true] at g
    rw [show 884+23*(k+1)=884+23*k+23 by omega]
    exact attached (d:=16) (ih g.2) g.1

private def accepts (patch edges west : Nat) :=
  agree 369 (west>>>1068) patch &&
    layers 8 (drive (fun r => edges >>> (2*r)) 1068 0 260 west)

private theorem cut_ok : accepts Cut.patch Cut.edges cutWest=true := by decide +kernel
private theorem print_ok : accepts Print.patch Print.edges printWest=true := by decide +kernel

private theorem install {p c z : Nat} (g : accepts p c z=true) (n : Nat) :
    Has (Direct.install 260 369 p c (carry 8 (Stream.tape program n))) (-1437) 1437 z := by
  rw [accepts,Bool.and_eq_true] at g
  exact attached (c:=fun r => c >>> (2*r)) (d:=260) (w:=369) (m:=1068)
    (carried (launch_tail n) g.2) g.1

theorem west (n : Nat) :
    Has ((step n).west (carry 8 (Stream.tape program (n+1)))) (-1437) 1437
      (if n%3=2 then printWest else cutWest) := by
  rw [step]
  split
  · exact install print_ok _
  · exact install cut_ok _

end Rule30.TagRelay.Apex.Tag
