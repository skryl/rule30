import Rule30.HiddenTileHollySixteenTenTagPin

/-! Suppressing one write preserves the surviving tail in both
of the recurrent contexts 1 and 11. The control outside the
edited bit is unchanged. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Pin
open Ivy.Bud (Stored check)
open Plan.Packed (join)
open Rule30.Packet (evolve)
open Fir (view)

def record (b : Bool) : State := if b then 9 else 1
def remaining (b : Bool) : State := if b then 1 else 0
def product (b : Bool) : State := if b then 6 else 5

theorem words (b : Bool) :
    tape (record b)=true::tape (remaining b) ∧
    tape (product b)=tape (remaining b)++[false,true,true] := by decide +revert +kernel

def width0 (b : Bool) : Nat := if b then 39 else 40
def value0 (b : Bool) : Nat := if b then 519470547864 else 357687525728
def cert0 (b : Bool) : Two.Feedback.Control.Dense.Steps := if b then [(39,"33331")] else [(40,"33331")]

def width1 (b : Bool) : Nat := if b then 39 else 40
def value1 (b : Bool) : Nat := if b then 260057847628 else 139262075558
def cert1 (b : Bool) : Nat := if b then 0x404801210c8c83bbba66420ccce084010120c4c439b18ffffb9b18ffff89a18d9c93dfdd else 0x404831310e6c63fffee6c21dddec8c809a18194936724b7b776724ffffb9b18ffffb9b18

def width2 (b : Bool) : Nat := if b then 38 else 40
def value2 (b : Bool) : Nat := if b then 52658982982 else 240374751875
def cert2 (b : Bool) : Nat := if b then 0x48402120c8c839b18ffffb9b18ffff89a18d9c93dfddb3b366624bbbb81210c8c839b18 else 0xe6c62deddd9c93fffee6c63fffe268636724ffffb9b18f7f77dfddb7b776724b7b776724

def width3 (b : Bool) : Nat := if b then 39 else 38
def value3 (b : Bool) : Nat := if b then 548056231363 else 140462328192
def cert3 (b : Bool) : Nat := if b then 0xd9c93dfddb7b776724f7f76deddd9c93dfddf7f76dedd194936724f7f77dfddb7b776724 else 0xc8c0098189999a0010808431310268606524d9c92deddd9c93dfddf7f77dfddb7b776724

def width4 (b : Bool) : Nat := if b then 37 else 39
def value4 (b : Bool) : Nat := if b then 120672406611 else 546627154112
def cert4 (b : Bool) : Nat := if b then 0x260626624bbbb81210c8c809a18d9c93dfddb7b776724ffff89a18194906524d9c93dfdd else 0xc8c01999a400800210c8c019918bbbb81210c8c83bbba66462eeeec4c439b18f7f77dfdd

def rest (b : Bool) : Route := if b then [(38,116953177472,0x3333b1300666680120c8c01999a404831310268606524d9c93dfddf7f76deddd9c93dfdd),
   (39,344745002214,0xc8c83bbba66420cccec4c01999a400820210048432320eeee8981899892eeeec4c439b18),
   (40,511323623363,0xb3b366624b3b366624bbbbb1310268636724ffffb9b18b7b776724f7f77dfddf7f77dfdd),
   (39,138416004144,0x8084311102286367047777b2320eeee8981899892eeeec44408a18d9c11dddec8c839b18),
   (39,36649942960,0xc44408a18d9c11dddec8c809a18d9c93fffe268636724f7f77dfddb7b776724ffffb9b18),
   (38,67039196632,0x268636724ffffb9b087777b22202286367047777b22202286367047777b2320268636724),
   (37,38368109686,0x66669002000843230066462eeee44c439b08777782120084832320e6c63dfddb7b776724),
   (36,63262413043,0x99892cecd190906424999980210c4c0098189999a0210c4c439b18b7b776724ffffb9b18),
   (33,1238034624,0x4832300260626666808401210c8c809a18194906524d9c93fffee6c62deddd9c93dfdd),
   (33,308976198,0x3333b230066462eeeec4c409a18d9c93fffee6c63dfddb7b746524194936724b7b776724),
   (32,4111078851,0x2286367047777b2320eeee89818999980210048010120c4c439b18f7f76dedd194936724),
   (30,641195824,0xc4c00981819092666680040021088c0199083333b130066462eeeec4c409a18d9c93dfdd),
   (29,67291056,0xffff89a18194906524194906524d9c93dfddf7f76dedd194936724b7b776724f7f77dfdd),
   (28,149898072,0xc8c01999a400820010808431310e6c63dfddb7b776724f7f77dfddb7b776724b7b776724)] else [(38,190555377222,0x99810cccec4c01999a004831300666690020808431310e6c62dedd194906524d9c93dfdd),
   (40,535066078659,0xb3b34642499892eeeec4c43bbba260626624bbbbb1310e6c62deddd9c93dfddf7f77dfdd),
   (40,914401779504,0xe6c63dfddf7f76cecd190926666808431310e6c63fffe228636704777782120c8c839b18),
   (40,1061930846128,0x843230066462eeeec4c43bbba66462eeee048432320e6c63fffee6c63fffee6c63dfdd),
   (40,117657518936,0xc88828a18d5d57dbd9777779f9d959576320b6b644524d9c11dddec8c809a18d9c93dfdd),
   (40,936004553974,0xe6c63fffee6c62deddd9c93fffee6c63dfddf7f76deddd9c93fffee6c63fffe268636724),
   (40,354329742419,0x404831310e6c63dfddf7f76deddd9c92dedd194936724ffff89a18d9c93fffee6c63dfdd),
   (40,310333660544,0xe6c63dfddb7b776724b7b776724ffffb9b18f7f77dfddb7b776724ffffb9b18ffffb9b18),
   (38,263140623590,0x268636724f7f76cecd190926624b3b366624bbbb81210c8c809a18194936724ffffb9b18),
   (36,30287286211,0x44c0098081109266043333b230026062666600843130066462eeeec4c409a18d9c93dfdd),
   (37,977050672,0x77778212088c839b087777b2320268636724f7f76deddd9c93fffee6c21dddec8c839b18),
   (37,36649942960,0xb7b776724ffff88a18d9c11dddec8c839b18f7f76deddd9c93fffe268606524194936724),
   (38,67039196632,0xb7b776724f7f77dfddb7b776724b7b776724b7b776724b7b776724b7b776724ffffb9b18),
   (37,38368109686,0x66669002000843230066462eeee44c439b08777782120084832320e6c63dfddb7b776724)]

set_option maxRecDepth 9000
set_option maxHeartbeats 50000000
set_option Elab.async false

theorem receipt (b : Bool) :
    check (width0 b) (value0 b) Print.land (cert0 b) 38 (message (record b))=true :=
  by decide +revert +kernel

theorem pass1 (b : Bool) :
    inspect (width1 b) (value1 b) 16 (23+width0 b)
      (join 1 23 command (value0 b)) 65535 (cert1 b)=true := by decide +revert +kernel

theorem pass2 (b : Bool) :
    inspect (width2 b) (value2 b) 16 (23+width1 b)
      (join 1 23 command (value1 b)) 65535 (cert2 b)=true := by decide +revert +kernel

theorem pass3 (b : Bool) :
    inspect (width3 b) (value3 b) 16 (23+width2 b)
      (join 1 23 command (value2 b)) 65535 (cert3 b)=true := by decide +revert +kernel

theorem pass4 (b : Bool) :
    inspect (width4 b) (value4 b) 16 (23+width3 b)
      (join 1 23 replacement (value3 b)) 65535 (cert4 b)=true := by decide +revert +kernel

theorem clocks (b : Bool) : ∀u : Fin 16,∀r : Fin 2,
    (evolve (join 1 23 replacement (value3 b)) u.val).testBit r.val=
      (Sixteen.clock u.val).testBit r.val := by decide +revert +kernel

theorem finish (b : Bool) : (rest b).length=14 ∧
    checkedPath (key (remaining b)) (width4 b) (value4 b) (rest b)=true :=
  by decide +revert +kernel

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Pin
