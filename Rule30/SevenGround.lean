import Rule30.RoutingSync
import Rule30.SevenTape

/-!
The idle instruction is a seven-cycle. Its infinite left tape returns
to the same phase after one instruction, under the joint shift of the
reader. At every 96-tick cut a 1,099-cell section farther left can serve
as a synchronizing buffer. The checks use just two packed binary strings.
-/
namespace Rule30.Routing.Seven
open Rule30.Packet Plan.Packed Op Sync

def ring : Nat :=
  0x1a714a826a348f5b9eeb33102bb7b77531b0525aff7111c4ec9aa9cbf84a0feee1fd37a6d276ea6230841d187240d5f0732130c2bcbabb53d32488621254e775853abaf68a6191b23be4976676930699f9d6bafef344be69124abed3e193b7862a6c2a67cfe9bd9f9e407824f46bdda7e41f5ae652fe169ad30ef89f92c2be4a29a4f744df39a0901b2

def dock : Nat := 0x9857e0a0bab8063a6bab8c2a5cd82e8c337573b76db50fe0d

def ground : Row := fun i =>
  if i < -196 then ring.testBit ((i+196)%1099).toNat
  else dock.testBit (i+196).toNat

theorem periodic (i : Int) (hi : i < -196) : ground (i-1099) = ground i := by
  rw [ground,ground,if_pos (by omega),if_pos hi,
    show (i-1099+196)%1099 = (i+196)%1099 by omega]

private def sample := join 1 64 (ring >>> 1035) (join 1 1099 ring dock)

private theorem crop {x : Row} {a n : Nat} {i : Int} (h : Has x i n a)
    (k m : Nat) (fits : k+m ≤ n) : Has x (i+k) m (a >>> k) := by
  intro j hj
  rw [Nat.testBit_shiftRight,h _ (by omega)]
  congr 1
  omega

private theorem window : Has ground (-1359) 1368 sample := by
  have a : Has ground (-1359) 64 (ring >>> 1035) := by
    intro i hi
    rw [Nat.testBit_shiftRight,ground,if_pos (by omega),
      show ((-1359+(i:Int)+196)%1099).toNat=1035+i by omega]
  have b : Has ground (-1295) 1099 ring := by
    intro i hi
    rw [ground,if_pos (by omega),show ((-1295+(i:Int)+196)%1099).toNat=i by omega]
  have c : Has ground (-196) 205 dock := by
    intro i _
    rw [ground,if_neg (by omega),show (-196+(i:Int)+196).toNat = i by omega]
  exact a.append (b.append c)

private theorem near (i : Int) (lo : -1336 ≤ i) (hi : i < 0) : tick ground i = ground i := by
  have output := (window.after (m:=1336) 16 (by decide)).replace (m:=1336) (by decide)
    (b:=sample >>> 23) (by decide +kernel)
  have input := crop window 23 1336 (by decide)
  have p : (i+1336).toNat < 1336 := by omega
  have eq := (output _ p).symm.trans (input _ p)
  rw [show -1359+↑(16:Nat)+↑(i+1336).toNat=i-7 by omega,
    show -1359+↑(23:Nat)+↑(i+1336).toNat=i by omega] at eq
  exact eq

theorem cycle : LeftEq (tick ground) ground := by
  have every (n : Nat) : ∀ i : Int, -n ≤ i → i < 0 → tick ground i = ground i := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i lo hi
      by_cases ok : -1336 ≤ i
      · exact near i ok hi
      have next : tick ground i = tick ground (i+1099) := by
        have e (x : Row) (j : Int) (t : Nat) :
            run (fun k => x (k-1099)) t j = run x t (j-1099) := by
          induction t generalizing j with
          | zero => rfl
          | succ t ih =>
            simp only [run,step,ih]
            congr 2 <;> omega
        unfold tick
        rw [show i-7=i+1099-7-1099 by omega,← e]
        apply light_cone
        intro j _ hj
        exact periodic j (by omega)
      rw [next,ih _ (by omega) (by omega)]
      have h := periodic (i+1099) (by omega)
      symm
      rwa [show i+1099-1099 = i by omega] at h
  exact fun i hi => every (-i).toNat i (by omega) hi

theorem fixed : LeftEq ground (pull false ground) := by
  apply restore _ _ cycle
  · exact (crop window 1342 17 (by decide)).replace (m:=17) (by decide)
      (b:=77999) (by decide +kernel)
  · have ok := (crop (window.after (m:=1344) 12 (by decide)) 1336 6
      (by decide)).replace (m:=6) (by decide) (b:=59) (by decide +kernel)
    intro i hi
    change Nat.testBit 59 i = run ground 12 (-(6:Int)+i+12-17)
    rw [ok i hi]
    congr 1
    omega

private def cuts : List Nat :=
  [26,29,34,39,43,57,64,86,90,94,98,144,150,159,167,176,
   180,183,191,196,210,215,234,254,267,274,280,326,329,332,343,346,
   351,355,365,371,375,382,395,416,424,440,445,461,464,482,497,504,
   512,516,524,532,535,540,545,561,569,586,594,599,607,619,622,638,
   641,648,655,668,676,683,696,705,710,726,735,738,757,764,770,776,
   803,818,825,832,836,839,842,877,881,887,894,900,915,933,942,948]

private theorem checked : test 1153 sample 0 961 cuts = true := by decide +kernel

/-- Each block of six commands consumes 138 cells in the G frame.
The 96 markers justify a retreat of at most 1,099 cells. -/
def stop (n : Nat) : Int := -260-1099*(n:Int)

private theorem subsection (n : Nat) : Has ground (stop (n+1)) 1153 sample := by
  induction n with
  | zero => exact fun i hi => window i (by omega)
  | succ n ih =>
    intro i hi
    rw [show stop (n+1+1)+i=stop (n+1)+i-1099 by unfold stop; omega,
      periodic _ (by unfold stop; omega)]
    exact ih i hi

theorem barrier {x y : Row} {l : Int} {n : Nat} (low : l ≤ stop (n+1))
    (e : Strip (slide ground 96) (slide x 96) (slide y 96) l (stop n-138)) :
    Strip ground x y l (stop (n+1)) := by
  rw [show stop n-138 = stop (n+1)+↑(961:Nat) by unfold stop; omega] at e
  have h := check checked (subsection n) (x:=x) (y:=y) (l:=l) (by omega) e
  simpa only [Int.natCast_zero,Int.add_zero] using h

end Rule30.Routing.Seven
